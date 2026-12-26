Ian Ray. December 25 2026.

...

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Subsingletons

module OrderedTypes.W-SetsfromTarskiLFP-SmallBasis
        (pt : propositional-truncations-exist)
        (fe : Fun-Ext)
        (pe : Prop-Ext)
       where

private
 fe' : FunExt
 fe' 𝓤 𝓥 = fe {𝓤} {𝓥}

open import MLTT.Spartan
open import UF.Equiv
open import UF.Logic
open import UF.Powerset-MultiUniverse
open import UF.Sets
open import UF.Sets-Properties
open import UF.Subsingletons-Properties
open import UF.SubtypeClassifier
open import OrderedTypes.SupLattice pt fe
open import OrderedTypes.SupLattice-SmallBasis pt fe

open AllCombinators pt fe
open PropositionalTruncation pt hiding (_∨_)
open import Locales.Frame pt fe hiding (⟨_⟩ ; join-of)

\end{code}

TODO: Check unused imports

We want to be able to have the monotone operator least pre-fixed point
theorem as a general assumption.

\begin{code}

module _ {𝓣 : Universe} {X : 𝓤 ̇}
         (f : 𝓟 {𝓣} X → 𝓟 {𝓣} X)
         (f-mono : (S T : 𝓟 {𝓣} X) → S ⊆ T → f S ⊆ f T)
       where

 has-least-pre-fixed-point : 𝓤 ⊔ (𝓣 ⁺) ̇
 has-least-pre-fixed-point =
  Σ S ꞉ 𝓟 {𝓣} X , (f S ⊆ S) × ((T : 𝓟 {𝓣} X) → f T ⊆ T → S ⊆ T)

TarskiLPFP-MonOp : (𝓣 : Universe) (X : 𝓤 ̇) → 𝓤 ⊔ (𝓣 ⁺) ̇
TarskiLPFP-MonOp 𝓣 X
 = (f : 𝓟 {𝓣} X → 𝓟 {𝓣} X) (f-mono : (S T : 𝓟 {𝓣} X) → S ⊆ T → f S ⊆ f T)
 → has-least-pre-fixed-point f f-mono

\end{code}

Note we may not need B to be set valued?

\begin{code}

module _ (A : 𝓤 ̇) (B : A → 𝓣 ̇)
         (A-set : is-set A) {- (B-set : (x : A) → is-set (B x)) -}
       where

 Branch : A → 𝓤 ̇
 Branch a = Σ p ꞉ (ℕ → A) , p 0 ＝ a

 Tree : (𝓤 ⊔ 𝓣)⁺ ̇
 Tree = Σ a ꞉ A , 𝓟 {𝓤 ⊔ 𝓣} (Branch a)

 Tree-is-set : is-set Tree
 Tree-is-set = Σ-is-set A-set (λ _ → powersets-are-sets'' fe fe pe)

 root : Tree → A
 root = pr₁

 branch-set : (t : Tree) → 𝓟 {𝓤 ⊔ 𝓣} (Branch (root t))
 branch-set = pr₂

 sup : (a : A) (f : B a → Tree) → Tree
 sup a f = (a , S)
  where
   S : 𝓟 (Branch a)
   S (p , _) = Ǝ b ꞉ B a , Σ 𝓺@(q , _) ꞉ Branch (root (f b)) ,
                 (𝓺 ∈ branch-set (f b)) × ((x : ℕ) → p (succ x) ＝ q x)

 W-constr : 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree → 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree
 W-constr S t
  = Ǝ a ꞉ A , Σ f ꞉ (B a → Tree) , ((b : B a) → f b ∈ S) × (t ＝ sup a f)

 W-constr-monotone : (S T : 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree)
                   → S ⊆ T
                   → W-constr S ⊆ W-constr T
 W-constr-monotone S T S⊆T t
  = ∥∥Ω-rec {_} {_} {_} {W-constr T t}
     (λ (a , f , f∈S , -) → ∣ (a , f , (λ b → S⊆T (f b) (f∈S b)) , -) ∣)

 module _ (lpfp : TarskiLPFP-MonOp ((𝓤 ⊔ 𝓣)⁺) Tree) where

  W-has-lpfp : has-least-pre-fixed-point W-constr W-constr-monotone
  W-has-lpfp = lpfp W-constr W-constr-monotone

  W-point : 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree
  W-point = pr₁ W-has-lpfp

  W-pre-fixed : W-constr W-point ⊆ W-point
  W-pre-fixed = pr₁ (pr₂ W-has-lpfp)

  W-least : (T : 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree) → W-constr T ⊆ T → W-point ⊆ T
  W-least = pr₂ (pr₂ W-has-lpfp)

\end{code}

We now show that W-point is closed under the sup operation.

\begin{code}

  W-point-closed-under-sup : (a : A) (f : B a → Tree)
                           → ((b : B a) → f b ∈ W-point)
                           → sup a f ∈ W-point
  W-point-closed-under-sup a f f∈W-point
   = W-pre-fixed (sup a f) ∣ (a , f , f∈W-point , refl) ∣

\end{code}

We now define the 𝕎-set on A and B.

\begin{code}

  𝕎-lpfp : (𝓤 ⊔ 𝓣)⁺ ̇
  𝕎-lpfp = 𝕋 W-point

  𝕎-is-set : is-set 𝕎-lpfp
  𝕎-is-set = Σ-is-set Tree-is-set
              (λ - → props-are-sets (holds-is-prop (W-point -)))

  sup-lpfp : (a : A) (f : B a → 𝕎-lpfp)
           → 𝕎-lpfp
  sup-lpfp a f
   = (sup a (𝕋-to-carrier W-point ∘ f) ,
      W-point-closed-under-sup a (𝕋-to-carrier W-point ∘ f)
                                 (𝕋-to-membership W-point ∘ f))

\end{code}

We now state the propositional induction principle.

\begin{code}
