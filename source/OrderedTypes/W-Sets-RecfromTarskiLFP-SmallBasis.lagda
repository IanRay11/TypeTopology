Ian Ray. December 25 2026.

We prove the recursion principle for W-sets from a pre-fixed point principle. 

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Subsingletons

module OrderedTypes.W-Sets-RecfromTarskiLFP-SmallBasis
        (pt : propositional-truncations-exist)
        (fe : Fun-Ext)
        (pe : Prop-Ext)
       where

private
 fe' : FunExt
 fe' 𝓤 𝓥 = fe {𝓤} {𝓥}

open import MLTT.Spartan
open import UF.Base
open import UF.Logic
open import UF.Powerset-MultiUniverse
open import UF.Sets
open import UF.Sets-Properties
open import UF.Subsingletons-FunExt
open import UF.Subsingletons-Properties
open import UF.SubtypeClassifier
open import OrderedTypes.W-SetsfromTarskiLFP-SmallBasis pt fe pe

open AllCombinators pt fe
open PropositionalTruncation pt hiding (_∨_)

\end{code}

TODO: Check for unused imports.

Note: We *may* not need to B to be set-valued.

\begin{code}

module _ (A : 𝓤 ̇) (B : A → 𝓣 ̇)
         (A-set : is-set A)
         (lpfp : TarskiLPFP-MonOp ((𝓤 ⊔ 𝓣)⁺) ((𝓤 ⊔ 𝓣)⁺))
       where

 open W-set-LPFP A B A-set lpfp

 module _ (X : ((𝓤 ⊔ 𝓣)⁺) ̇) (X-set : is-set X)
          (sup-x : (a : A) → (B a → 𝕎-lpfp) → (B a → X) → X)
        where

  𝕎×-is-set : is-set (𝕎-lpfp × X)
  𝕎×-is-set = ×-is-set 𝕎-is-set X-set

  graph-constr : 𝓟 {(𝓤 ⊔ 𝓣)⁺} (𝕎-lpfp × X) → 𝓟 {(𝓤 ⊔ 𝓣)⁺} (𝕎-lpfp × X)
  graph-constr S (w , x)
   = Ǝ a ꞉ A , Σ f ꞉ (B a → 𝕎-lpfp) , Σ f' ꞉ (B a → X) ,
      ((b : B a) → (f b , f' b) ∈ S) × (w ＝ sup a f) × (x ＝ sup-x a f f')

  graph-constr-monotone : (S T : 𝓟 {(𝓤 ⊔ 𝓣)⁺} (𝕎-lpfp × X))
                        → S ⊆ T
                        → graph-constr S ⊆ graph-constr T
  graph-constr-monotone S T S⊆T (w , x)
   = ∥∥Ω-rec {_} {_} {_} {graph-constr T (w , x)}
      (λ (a , f , f' , ∈S , w＝sup , x＝sup-x)
       → ∣ a , f , f' , (λ b → S⊆T (f b , f' b) (∈S b)) , w＝sup , x＝sup-x ∣)

  graph-has-lpfp : has-least-pre-fixed-point graph-constr graph-constr-monotone
  graph-has-lpfp = lpfp (𝕎-lpfp × X) graph-constr graph-constr-monotone

  graph-point : 𝓟 {(𝓤 ⊔ 𝓣)⁺} (𝕎-lpfp × X)
  graph-point = pr₁ graph-has-lpfp

  graph-pre-fixed : graph-constr graph-point ⊆ graph-point
  graph-pre-fixed = pr₁ (pr₂ graph-has-lpfp)

  graph-least : (T : 𝓟 (𝕎-lpfp × X)) → graph-constr T ⊆ T
              → graph-point ⊆ T
  graph-least = pr₂ (pr₂ graph-has-lpfp)

  sup∈graph : (a : A) (f : B a → 𝕎-lpfp) (f' : B a → X)
            → ((b : B a) → (f b , f' b) ∈ graph-point)
            → (sup a f , sup-x a f f') ∈ graph-point
  sup∈graph a f f' ff'∈graph = graph-pre-fixed (sup a f , sup-x a f f')
                                ∣ a , f , f' , ff'∈graph , refl , refl ∣

  graph-canonical-forms : graph-point ⊆ graph-constr graph-point
  graph-canonical-forms
   = graph-least (graph-constr graph-point)
      (graph-constr-monotone (graph-constr graph-point) graph-point
       graph-pre-fixed)

\end{code}

Using canonical forms we can prove some uniqueness lemmas which prove useful.

\begin{code}

  graph-uniqueness : (w : 𝕎-lpfp) (x y : X)
                   → (w , x) ∈ graph-point
                   → (w , y) ∈ graph-point
                   → x ＝ y
  graph-uniqueness
   = 𝕎-prop-induction-lpfp
      (λ - →
       ((x y : X) → (- , x) ∈ graph-point → (- , y) ∈ graph-point → x ＝ y) ,
        Π₄-is-prop fe (λ _ _ _ _ → X-set))
      I
   where
    I : (a : A) (f : B a → 𝕎-lpfp)
      → ((b : B a) (x y : X)
         → (f b , x) ∈ graph-point
         → (f b , y) ∈ graph-point
         → x ＝ y)
      → (x y : X)
      → (sup a f , x) ∈ graph-point
      → (sup a f , y) ∈ graph-point
      → x ＝ y
    I a f IH x y supx∈ supy∈ = {!!}

\end{code}

We need to show that this relation is functional and extract the recursive
function and associated computation rule.

\begin{code}

  graph-functional : 𝓟 {(𝓤 ⊔ 𝓣) ⁺} 𝕎-lpfp
  graph-functional w
   = ((∃! x ꞉ X , (w , x) ∈ graph-point) , being-singleton-is-prop fe)

  graph-is-functional : (w : 𝕎-lpfp)
                      → w ∈ graph-functional
  graph-is-functional
   = 𝕎-prop-induction-lpfp graph-functional I
   where
    I : (a : A) (f : B a → 𝕎-lpfp)
      → ((b : B a) → f b ∈ graph-functional)
      → sup a f ∈ graph-functional
    I a f f∈ = ((sup-x a f f' , sup∈graph a f f' ff'∈) , C)
     where
      f' : B a → X
      f' b = (pr₁ ∘ pr₁) (f∈ b)
      ff'∈ : (b : B a) → (f b , f' b) ∈ graph-point
      ff'∈ b = (pr₂ ∘ pr₁) (f∈ b)
      C : is-central _ (sup-x a f f' , sup∈graph a f f' ff'∈)
      C (x , supx∈)
       = to-subtype-＝ (λ - → holds-is-prop (graph-point (sup a f , -)))
          (graph-uniqueness (sup a f) (sup-x a f f') x
           (sup∈graph a f f' ff'∈) supx∈)

  recursive-function : 𝕎-lpfp → X
  recursive-function w = (pr₁ ∘ pr₁) (graph-is-functional w)

  recursive-function∈graph : (w : 𝕎-lpfp)
                           → (w , recursive-function w) ∈ graph-point
  recursive-function∈graph w = pr₂ (pr₁ (graph-is-functional w))

  recursive-computation
   : (a : A) (f : B a → 𝕎-lpfp)
   → recursive-function (sup a f) ＝ sup-x a f (recursive-function ∘ f)
  recursive-computation a f
   = graph-uniqueness (sup a f) (recursive-function (sup a f))
      (sup-x a f (recursive-function ∘ f)) (recursive-function∈graph (sup a f))
      (sup∈graph a f (recursive-function ∘ f) (recursive-function∈graph ∘ f))
