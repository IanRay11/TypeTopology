Ian Ray and Carlo Angiuli. 29th October 2026.

...

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Subsingletons
open import UF.Univalence

module UF.DedekindInfiniteSets
        (pt : propositional-truncations-exist)
        (fe : Fun-Ext)
        (pe : Prop-Ext)
        (ua : Univalence)
       where

private
 fe' : FunExt
 fe' 𝓤 𝓥 = fe {𝓤} {𝓥}

open import Factorial.PlusOneLC
open import MLTT.Spartan
open import MLTT.Two-Properties
open import MLTT.Plus-Properties
open import UF.Base
open import UF.DiscreteAndSeparated
open import UF.Embeddings
open import UF.Equiv
open import UF.EquivalenceExamples
open import UF.Equiv-FunExt
open import UF.Subsingletons
open import UF.Subsingletons-Properties
open import UF.Subsingletons-FunExt
open import UF.Sets
open import UF.Sets-Properties
open import UF.UniverseEmbedding
open import ReflexiveGraphs.Constructions using
             (refl-graph-×; cotensor-refl-graph; Δ; total-refl-graph)
open import ReflexiveGraphs.Displayed
open import ReflexiveGraphs.DisplayedUnivalent
open import ReflexiveGraphs.Lenses
open import ReflexiveGraphs.Type
open import ReflexiveGraphs.UnbiasedLenses
open import ReflexiveGraphs.Univalent
open import ReflexiveGraphs.UnivalentClosureProperties
open import ReflexiveGraphs.UnivalentFamilies

\end{code}

TODO: Check imports.

TODO: Spellcheck.

We define the type of dedekind infinite sets.

\begin{code}

record is-dedekind-infinite-set (I : 𝓤 ̇) : 𝓤 ⁺ ̇
 where
 field
  is-set-Inf : is-set I
  el-Inf : I
  map-Inf : I → I
  map-inj : (x y : I) → map-Inf x ＝ map-Inf y → x ＝ y
  el-not-img : (x : I) → ¬ (map-Inf x ＝ el-Inf)

Dedekind-Infinite : (𝓤 : Universe) → 𝓤 ⁺ ̇
Dedekind-Infinite 𝓤 = Σ I ꞉ 𝓤 ̇ , is-dedekind-infinite-set I

\end{code}

We now give some examples of large* dedekind infinite sets.

*By large we mean the underlying type itself lives in a successor universe.*

----------------------------------------------------------------------------

Example 1:

TODO: Description

\begin{code}

module _ (𝓤 : Universe) where

 Church-Nat : 𝓤 ⁺ ̇
 Church-Nat = (X : hSet 𝓤)
            → underlying-set X
            → (underlying-set X → underlying-set X)
            → underlying-set X

 Church-Nat-is-Set : is-set Church-Nat
 Church-Nat-is-Set = Π-is-set fe (λ (_ , X-set) → Π₂-is-set fe (λ _ _ → X-set))

 _×-set_ : (X Y : hSet 𝓤) → hSet 𝓤
 (X , X-set) ×-set (Y , Y-set) = ((X × Y) , ×-is-set X-set Y-set)

 Church-pred : Church-Nat → Church-Nat
 Church-pred n X xz xs = pr₁ (n (X ×-set X) (xz , xz) (λ (_ , p) → (p , xs p)))

 Church-zero : Church-Nat
 Church-zero X xz xs = xz

 Church-suc : Church-Nat → Church-Nat
 Church-suc n X xz xs = xs (n X xz xs)

 _ : Church-pred (Church-suc Church-zero) ＝ Church-zero
 _ = refl

 Church-pred-cancels : Church-Nat → (𝓤 ⁺) ̇
 Church-pred-cancels n = Church-pred (Church-suc n) ＝ n

 Church-pred-cancels-is-prop : (n : Church-Nat) → is-prop (Church-pred-cancels n)
 Church-pred-cancels-is-prop n = Church-Nat-is-Set

 PredNat : (𝓤 ⁺) ̇
 PredNat = Σ n ꞉ Church-Nat , Church-pred-cancels n

 PredNat-is-set : is-set PredNat
 PredNat-is-set
  = Σ-is-set Church-Nat-is-Set (λ - → props-are-sets (Church-pred-cancels-is-prop -))

 pred-cancels-zero : Church-pred-cancels Church-zero
 pred-cancels-zero = refl

 pred-cancels-suc : (n : Church-Nat)
                  → Church-pred-cancels n
                  → Church-pred-cancels (Church-suc n)
 pred-cancels-suc n pred-can
  = dfunext fe (λ X → dfunext fe (λ xz → dfunext fe (λ xs → ap xs (I X xz xs))))
  where
   I : (X : hSet 𝓤)
     → (xz : underlying-set X)
     → (xs : underlying-set X → underlying-set X)
     → (Church-pred (Church-suc n)) X xz xs ＝ n X xz xs
   I X xz xs = happly (happly (happly pred-can X) xz) xs

 suc-is-injective : (n m : Church-Nat)
                  → Church-pred-cancels n
                  → Church-pred-cancels m
                  → Church-suc n ＝ Church-suc m
                  → n ＝ m
 suc-is-injective n m pred-can-n pred-can-m suc-n＝suc-m
  = n                           ＝⟨ pred-can-n ⁻¹ ⟩
    Church-pred (Church-suc n)  ＝⟨ ap Church-pred suc-n＝suc-m ⟩
    Church-pred (Church-suc m)  ＝⟨ pred-can-m ⟩
    m                           ∎

 suc-zero-disjoint : (n : Church-Nat)
                   → ¬ (Church-suc n ＝ Church-zero)
 suc-zero-disjoint n suc-n＝zero = zero-is-not-one II
  where
   𝟚-set : hSet 𝓤
   𝟚-set = (Lift 𝓤 𝟚 , equiv-to-set (Lift-≃ 𝓤 𝟚) 𝟚-is-set)
   I : lift 𝓤 ₀ ＝ lift 𝓤 ₁
   I = happly (happly (happly suc-n＝zero 𝟚-set) (lift 𝓤 ₁)) (λ _ → lift 𝓤 ₀)
   II : ₀ ＝ ₁
   II = ₀                 ＝⟨ ε-Lift 𝓤 ₀ ⁻¹ ⟩
        lower (lift 𝓤 ₀)  ＝⟨ ap lower I ⟩
        lower (lift 𝓤 ₁)  ＝⟨ ε-Lift 𝓤 ₁ ⟩
        ₁                 ∎

 open is-dedekind-infinite-set

 Pred-Nat-is-dedekind-infinite : is-dedekind-infinite-set PredNat
 Pred-Nat-is-dedekind-infinite .is-set-Inf = PredNat-is-set
 Pred-Nat-is-dedekind-infinite .el-Inf = (Church-zero , pred-cancels-zero)
 Pred-Nat-is-dedekind-infinite .map-Inf (n , pred-can-n)
  = (Church-suc n , pred-cancels-suc n pred-can-n)
 Pred-Nat-is-dedekind-infinite .map-inj (n , pred-can-n) (m , pred-can-m) suc-n＝suc-m
  = to-subtype-＝ Church-pred-cancels-is-prop
     (suc-is-injective n m pred-can-n pred-can-m (ap pr₁ suc-n＝suc-m))
 Pred-Nat-is-dedekind-infinite .el-not-img (n , pred-can-n) suc＝zero
  = suc-zero-disjoint n (ap pr₁ suc＝zero)

\end{code}

----------------------------------------------------------------------------

Example 2:

Rigid N+1-algebras:

Recall, an N+1-algebra consists of a type X together with a point x₀ : X and a
map s : X → X (this data can also be assembled as a map X + 1 → X). Then a
morphism of N+1-algebras (X , x₀ , s) and (Y , y₀ , s') is a map f : X → Y such
that f(x₀) ＝ y₀ and s' ∘ f ∼ f ∘ s. Finally, and isomorphism of N+1-algebras is
a morphism for which f : X → Y is an equivalence. We say thatan N+1-algebra is
rigid if the type of automorphisms is contractible (another way to say this is
there are no non-trivial automorphisms). Using univalence we can show that the
type of rigid N+1-algebras is a dedekind infinite set.

Note: This is the final version of our initial idea, which was to construct a
dedekind infinite type out of a structure pair with contractible structured
automorphisms. We then realized we could remove the univalence requirement using
Church numerals (see Example 1) and the result is a much simpler construction
of a dedekind infinite set. We will maintain the code that follows if only for
historical context.

\begin{code}

N+1-Algebra : (𝓤 : Universe) → 𝓤 ⁺ ̇
N+1-Algebra 𝓤 = Σ X ꞉ 𝓤 ̇ , X × (X → X)

_→N+1_ : (N+1-Algebra 𝓤) → (N+1-Algebra 𝓣) → 𝓤 ⊔ 𝓣 ̇
(X , x₀ , s) →N+1 (Y , y₀ , s')
 = Σ f ꞉ (X → Y) , (f x₀ ＝ y₀) × (f ∘ s ∼ s' ∘ f)

_≅N+1_ : (N+1-Algebra 𝓤) → (N+1-Algebra 𝓣) → 𝓤 ⊔ 𝓣 ̇
𝓧 ≅N+1 𝓨 = Σ (f , _) ꞉ 𝓧 →N+1 𝓨 , is-equiv f

_≅'N+1_ : (N+1-Algebra 𝓤) → (N+1-Algebra 𝓣) → 𝓤 ⊔ 𝓣 ̇
𝓧@(X , x₀ , s) ≅'N+1 𝓨@(Y , y₀ , s')
 = Σ e ꞉ X ≃ Y , ((⌜ e ⌝ x₀) ＝ y₀) × (⌜ e ⌝ ∘ s ∼ s' ∘ ⌜ e ⌝)

≅N+1≃≅'N+1 : (𝓧 : N+1-Algebra 𝓤) (𝓨 : N+1-Algebra 𝓣)
           → (𝓧 ≅N+1 𝓨) ≃ (𝓧 ≅'N+1 𝓨)
≅N+1≃≅'N+1 𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s')
 = (Σ (f , _) ꞉ 𝓧 →N+1 𝓨 , is-equiv f)                                 ≃⟨ I ⟩
   (Σ f ꞉ (X → Y) , ((f x₀ ＝ y₀) × (f ∘ s ∼ s' ∘ f)) × (is-equiv f))  ≃⟨ II ⟩
   (Σ f ꞉ (X → Y) , (is-equiv f) × ((f x₀ ＝ y₀) × (f ∘ s ∼ s' ∘ f)))  ≃⟨ ≃-sym I ⟩
   (Σ e ꞉ X ≃ Y , ((⌜ e ⌝ x₀) ＝ y₀) × (⌜ e ⌝ ∘ s ∼ s' ∘ ⌜ e ⌝))       ■
    where
     I = Σ-assoc
     II = Σ-cong (λ _ → ×-comm)

\end{code}

We use SIP in the form of unbiased univalent reflexive graph lenses to
characterize the identity type of N+1-Algebra.

\begin{code}

module _ (𝓤 : Universe) where

 N+1-unbiased-lens : Unbiased-Lens 𝓤 𝓤 (universe-refl-graph 𝓤)
 N+1-unbiased-lens
  = (I , record
          {lext = λ {X Y : 𝓤 ̇} (e : X ≃ Y) ((r₁ , r₂) : X × (X → X))
                → (⌜ e ⌝ r₁ , ⌜ e ⌝ ∘ r₂);
           rext = λ {X Y : 𝓤 ̇} (e : X ≃ Y) ((r₁ , r₂) : Y × (Y → Y))
                → (r₁ , r₂ ∘ ⌜ e ⌝);
           ext-refl = λ {X : 𝓤 ̇} ((r₁ , r₂) : X × (X → X)) → (refl , ∼-refl);
           rext-refl = λ {X : 𝓤 ̇} ((r₁ , r₂) : X × (X → X)) → (refl , ∼-refl)})
  where
   I : {X Y : 𝓤 ̇} → X ≃ Y → Refl-Graph 𝓤 𝓤
   I {X} {Y} e = Δ Y ⊗ (X ➙ Δ Y)

 N+1-unbiased-lens-is-univalent
  : unbiased-lens-is-univalent (universe-refl-graph 𝓤) N+1-unbiased-lens
 N+1-unbiased-lens-is-univalent {X} {Y} e
  = univalence-closed-under-× (Δ Y) (X ➙ Δ Y)
     (discrete-refl-graph-is-univalent Y)
     (univalence-closed-under-cotensor fe X (Δ Y)
      (discrete-refl-graph-is-univalent Y))

 N+1-unbiased-lens-display
  : Displayed-Refl-Graph 𝓤 𝓤 (universe-refl-graph 𝓤)
 N+1-unbiased-lens-display
  = disp± (universe-refl-graph 𝓤) N+1-unbiased-lens

 N+1-unbiased-lens-display-univalent
  : is-displayed-univalent-refl-graph (universe-refl-graph 𝓤)
     N+1-unbiased-lens-display 
 N+1-unbiased-lens-display-univalent
  = disp-unbiased-lens-univalent (universe-refl-graph 𝓤) N+1-unbiased-lens
      (λ - → N+1-unbiased-lens-is-univalent (≃-refl -))

 N+1-unbiased-lens-total
  : Refl-Graph (𝓤 ⁺) 𝓤
 N+1-unbiased-lens-total
  = total-refl-graph (universe-refl-graph 𝓤) N+1-unbiased-lens-display

 private
  observation : ⟨ N+1-unbiased-lens-total ⟩ ＝ N+1-Algebra 𝓤
  observation = refl

 N+1-unbiased-lens-total-univalent
  : is-univalent-refl-graph N+1-unbiased-lens-total 
 N+1-unbiased-lens-total-univalent
  = univalence-closed-under-total (universe-refl-graph 𝓤) N+1-unbiased-lens-display
     (univalent-universe-is-univalent-family 𝓤 (ua 𝓤))
     N+1-unbiased-lens-display-univalent

\end{code}

We now give the characterization of the identity type of N+1-algebras.

\begin{code}

 N+1-Algebra-＝-characterization : (𝓧 : N+1-Algebra 𝓤) (𝓨 : N+1-Algebra 𝓤)
                                 → (𝓧 ＝ 𝓨) ≃ (𝓧 ≅N+1 𝓨)
 N+1-Algebra-＝-characterization 𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s')
  = ≃-comp I (≃-sym (≅N+1≃≅'N+1 𝓧 𝓨))
  where
   I : (𝓧 ＝ 𝓨) ≃ (𝓧 ≅'N+1 𝓨)
   I = id-equiv-edge (N+1-unbiased-lens-total , N+1-unbiased-lens-total-univalent)
        𝓧 𝓨

\end{code}

Using similar machinary we give a characterization of the identity type of morphisms
of N+1-Algebras.

\begin{code}

 →N+1-unbiased-lens
  : (𝓧@(X , x₀ , s) : N+1-Algebra 𝓤) (𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
  → Unbiased-Lens 𝓤 𝓤 (X ➙ Δ Y)
 →N+1-unbiased-lens 𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s')
  = (I , record{lext = λ {f g : X → Y} (H : f ∼ g)
                         ((f-point , f-comm) : (f x₀ ＝ y₀) × f ∘ s ∼ s' ∘ f)
                       → (f-point , (λ (x : X) → f-comm x ∙ ap s' (H x)));
                rext = λ {f g : X → Y} (H : f ∼ g)
                         ((g-point , g-comm) : (g x₀ ＝ y₀) × g ∘ s ∼ s' ∘ g)
                       → ((H x₀ ∙ g-point) , (λ (x : X) → H (s x) ∙ g-comm x));
                ext-refl = λ {f : X → Y}
                             ((f-point , f-comm) : (f x₀ ＝ y₀) × f ∘ s ∼ s' ∘ f)
                           → ((refl-left-neutral ⁻¹) ,
                              dfunext fe (λ (_ : X) → refl-left-neutral ⁻¹));
                rext-refl = λ {f : X → Y}
                              ((f-point , f-comm) : (f x₀ ＝ y₀) × f ∘ s ∼ s' ∘ f)
                            → ((refl-left-neutral ⁻¹) ,
                               dfunext fe (λ (_ : X) → refl-left-neutral ⁻¹))})
  where
   I : {f g : X → Y} → f ∼ g → Refl-Graph 𝓤 𝓤
   I {f} {g} H = Δ (f x₀ ＝ y₀) ⊗ Δ (f ∘ s ∼ s' ∘ g)

 →N+1-unbiased-lens-is-univalent
  : (𝓧@(X , x₀ , s) : N+1-Algebra 𝓤) (𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
  → unbiased-lens-is-univalent (X ➙ Δ Y) (→N+1-unbiased-lens 𝓧 𝓨)
 →N+1-unbiased-lens-is-univalent 𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s') {f} {g} H
  = univalence-closed-under-× (Δ (f x₀ ＝ y₀)) (Δ (f ∘ s ∼ s' ∘ g))
     (discrete-refl-graph-is-univalent (f x₀ ＝ y₀))
     (discrete-refl-graph-is-univalent (f ∘ s ∼ s' ∘ g))

 →N+1-unbiased-lens-total-univalent
  : (𝓧@(X , x₀ , s) : N+1-Algebra 𝓤) (𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
  → is-univalent-refl-graph
     (total-refl-graph (X ➙ Δ Y) (disp± (X ➙ Δ Y) (→N+1-unbiased-lens 𝓧 𝓨)))
 →N+1-unbiased-lens-total-univalent 𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s')
  = univalence-closed-under-total (X ➙ Δ Y)
     (disp± (X ➙ Δ Y) (→N+1-unbiased-lens 𝓧 𝓨))
     (univalence-closed-under-cotensor fe X (Δ Y)
      (discrete-refl-graph-is-univalent Y))
     (disp-unbiased-lens-univalent (X ➙ Δ Y) (→N+1-unbiased-lens 𝓧 𝓨)
      (λ - → →N+1-unbiased-lens-is-univalent 𝓧 𝓨 ∼-refl))

 →N+1-＝-characterization
  : (𝓧@(X , x₀ , s) : N+1-Algebra 𝓤) (𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
  → (𝓯@(f , f-point , f-comm) 𝓰@(g , g-point , g-comm) : 𝓧 →N+1 𝓨)
  → (𝓯 ＝ 𝓰)
  ≃ (Σ H ꞉ (f ∼ g) , (f-point ＝ H x₀ ∙ g-point)
                   × (∼-trans f-comm (∼-ap-∘ s' H) ＝ ∼-trans (H ∘ s) g-comm))
 →N+1-＝-characterization 𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s')
  𝓯@(f , f-point , f-comm) 𝓰@(g , g-point , g-comm)
   = id-equiv-edge
      (total-refl-graph (X ➙ Δ Y) (disp± (X ➙ Δ Y) (→N+1-unbiased-lens 𝓧 𝓨)) ,
        →N+1-unbiased-lens-total-univalent 𝓧 𝓨) 𝓯 𝓰

\end{code}

Since we will use this characterization heavily we will give a name to the maps
going foreward and backward along the equivalence.

\begin{code}

 →N+1-＝-char-foreward
  : (𝓧@(X , x₀ , s) : N+1-Algebra 𝓤) (𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
  → (𝓯@(f , f-point , f-comm) 𝓰@(g , g-point , g-comm) : 𝓧 →N+1 𝓨)
  → (𝓯 ＝ 𝓰)
  → (Σ H ꞉ (f ∼ g) , (f-point ＝ H x₀ ∙ g-point)
                   × (∼-trans f-comm (∼-ap-∘ s' H) ＝ ∼-trans (H ∘ s) g-comm))
 →N+1-＝-char-foreward 𝓧 𝓨 𝓯 𝓰 = ⌜ (→N+1-＝-characterization 𝓧 𝓨 𝓯 𝓰) ⌝

 →N+1-＝-char-backward
  : (𝓧@(X , x₀ , s) : N+1-Algebra 𝓤) (𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
  → (𝓯@(f , f-point , f-comm) 𝓰@(g , g-point , g-comm) : 𝓧 →N+1 𝓨)
  → (Σ H ꞉ (f ∼ g) , (f-point ＝ H x₀ ∙ g-point)
                   × (∼-trans f-comm (∼-ap-∘ s' H) ＝ ∼-trans (H ∘ s) g-comm))
  → (𝓯 ＝ 𝓰)
 →N+1-＝-char-backward 𝓧 𝓨 𝓯 𝓰 = ⌜ (→N+1-＝-characterization 𝓧 𝓨 𝓯 𝓰) ⌝⁻¹

\end{code}

We will now construct the point of N+1-Algebra and an endomap on N+1-Algebra's which
is injective by not surjective with respect to ≅N+1.

\begin{code}

 point-N+1 : N+1-Algebra 𝓤
 point-N+1 = (𝟙 , ⋆ , id)

 succ-N+1 : N+1-Algebra 𝓤 → N+1-Algebra 𝓤
 succ-N+1 (X , x₀ , s) = ((X + 𝟙{𝓤}) , inr ⋆ , s+)
  module succ-data where
   s+ : X + 𝟙 → X + 𝟙
   s+ (inl x) = inl (s x)
   s+ (inr ⋆) = inl x₀

 point-is-not-succ-N+1 : (𝓧 : N+1-Algebra 𝓤)
                       → ¬ (succ-N+1 𝓧 ＝ point-N+1)
 point-is-not-succ-N+1 (X , x₀ , s) point＝map𝓧 = ⌜ X≃𝟘 ⌝ x₀
  where
   𝟙＝X+𝟙 : X + 𝟙 ＝ 𝟙
   𝟙＝X+𝟙 = ap pr₁ point＝map𝓧
   X+𝟙≃𝟙 : X + 𝟙 ≃ 𝟙
   X+𝟙≃𝟙 = idtoeq (X + 𝟙) 𝟙 𝟙＝X+𝟙
   X≃𝟘 : X ≃ 𝟘
   X≃𝟘 = adjoined-point-contractible-implies-empty X X+𝟙≃𝟙

\end{code}

To show that succ is injective we need some boiler plate that allows us to create
a new map X → Y, from a left-cancellable map X + 1 → Y + 1. This machinary will
also be useful in showing the rigidity (to be defined) is closed under the successor.

\begin{code}

 module succ-lc (𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s') : N+1-Algebra 𝓤)
                (𝓯@(f ,  f-point , f-comm) : succ-N+1 𝓧 →N+1 succ-N+1 𝓨)
                (f-lc : left-cancellable f)
        where

  open succ-data

  succ-lc-map : X → Y
  succ-lc-map x = pr₁ (inl-preservation f f-point f-lc x)

  succ-lc∼ : (x : X) → f (inl x) ＝ inl (succ-lc-map x)
  succ-lc∼ x = pr₂ (inl-preservation f f-point f-lc x)

  succ-lc-point : succ-lc-map x₀ ＝ y₀
  succ-lc-point
   = inl-lc (succ-lc∼ x₀ ⁻¹ ∙ f-comm (inr ⋆) ∙ ap (s+ Y y₀ s') f-point)
  {- inl-lc (inl (succ-lc-map x₀)  ＝⟨ succ-lc-map∼ x₀ ⁻¹ ⟩
     f (inl x₀)                    ＝⟨by-definition⟩
     f (s+ X x₀ s (inr ⋆))         ＝⟨ f-comm (inr ⋆) ⟩
     s+ Y y₀ s' (f (inr ⋆))        ＝⟨ ap (s+ Y y₀ s') f-point ⟩
     s+ Y y₀ s' (inr ⋆)            ＝⟨by-definition⟩
     inl y₀                        ∎) -}

  succ-lc-comm : succ-lc-map ∘ s ∼ s' ∘ succ-lc-map
  succ-lc-comm x
   = inl-lc (succ-lc∼ (s x) ⁻¹ ∙ f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x))
   {- inl-lc (inl (succ-lc-map (s x))   ＝⟨ succ-lc-map∼ (s x) ⁻¹ ⟩
      f (inl (s x))                     ＝⟨by-definition⟩
      f (s+ X x₀ s (inl x))             ＝⟨ f-comm (inl x) ⟩
      s+ Y y₀ s' (f (inl x))            ＝⟨ ap (s+ Y y₀ s') (succ-lc-map∼ x) ⟩
      s+ Y y₀ s' (inl (succ-lc-map x))  ＝⟨by-definition⟩
      inl (s' (succ-lc-map x))          ∎) -}

  succ-lc-comm-lemma : (x : X)
                     → succ-lc∼ (s x) ∙ ap inl (succ-lc-comm x)
                     ＝ f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x)
  succ-lc-comm-lemma x
   = succ-lc∼ (s x) ∙ ap inl (succ-lc-comm x)                             ＝⟨ I ⟩
     succ-lc∼ (s x) ∙
     (succ-lc∼ (s x) ⁻¹ ∙ f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x))  ＝⟨ II ⟩
     succ-lc∼ (s x) ∙ succ-lc∼ (s x) ⁻¹
      ∙ (f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x))                   ＝⟨ III ⟩
     f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x)                        ∎
   where
    I = ap (succ-lc∼ (s x) ∙_) (inl-lc-is-section
            (succ-lc∼ (s x) ⁻¹ ∙ f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x)))
    II = ap (succ-lc∼ (s x) ∙_) (∙assoc (succ-lc∼ (s x) ⁻¹) (f-comm (inl x))
                                        (ap (s+ Y y₀ s') (succ-lc∼ x))) ∙
         ∙assoc (succ-lc∼ (s x)) (succ-lc∼ (s x) ⁻¹)
                (f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x)) ⁻¹
    III = ap (_∙ (f-comm (inl x) ∙ ap (s+ Y y₀ s') (succ-lc∼ x)))
             (right-inverse (succ-lc∼ (s x)) ⁻¹) ∙ refl-left-neutral

  succ-lc-→N+1 : 𝓧 →N+1 𝓨
  succ-lc-→N+1 = (succ-lc-map , succ-lc-point , succ-lc-comm)

  succ-lc-is-equiv : is-equiv f → is-equiv succ-lc-map
  succ-lc-is-equiv f-equiv
   = vv-equivs-are-equivs succ-lc-map
      (λ (y : Y) → equiv-to-singleton (I y) (equivs-are-vv-equivs f f-equiv (inl y)))
   where
    module succ-inj where
    I : (y : Y) → fiber succ-lc-map y ≃ fiber f (inl y)
    I y = (Σ x ꞉ X , succ-lc-map x ＝ y)                     ≃⟨ III ⟩
          (Σ x ꞉ X , inl (succ-lc-map x) ＝ inl y)   ≃⟨ IV ⟩
          (Σ x ꞉ X , f (inl x) ＝ inl y)                     ≃⟨ V ⟩
          (Σ x ꞉ X + 𝟙 , f x ＝ inl y)                       ■
     where
      II = inl-is-embedding Y 𝟙 
      III = Σ-cong
             (λ - → (ap inl , embedding-gives-embedding' inl II (succ-lc-map -) y))
      IV = Σ-cong (λ - → ＝-cong-l (inl (succ-lc-map -)) (inl y) (succ-lc∼ - ⁻¹))
      m : (Σ x ꞉ X , f (inl x) ＝ inl y) → (Σ x ꞉ X + 𝟙 , f x ＝ inl y)
      m (x , p) = (inl x , p)
      m' : (Σ x ꞉ X + 𝟙 , f x ＝ inl y) → (Σ x ꞉ X , f (inl x) ＝ inl y)
      m' (inl x , p) = (x , p)
      m' (inr ⋆ , p) = 𝟘-elim (+disjoint (p ⁻¹ ∙ f-point))
      mm'∼id : m ∘ m' ∼ id
      mm'∼id (inl x , p) = refl
      mm'∼id (inr ⋆ , p) = 𝟘-elim (+disjoint (p ⁻¹ ∙ f-point))
      V = (m , qinvs-are-equivs m (m' , ∼-refl , mm'∼id)) 

 succ-injective-N+1 : (𝓧 𝓨 : N+1-Algebra 𝓤)
                    → succ-N+1 𝓧 ≅N+1 succ-N+1 𝓨
                    → 𝓧 ≅N+1 𝓨
 succ-injective-N+1
  𝓧@(X , x₀ , s) 𝓨@(Y , y₀ , s') (𝓯@(f , f-point , f-comm) , f-equiv)
  = (succ-lc-→N+1 , succ-lc-is-equiv f-equiv)
  where
   open succ-lc 𝓧 𝓨 𝓯 (equivs-are-lc f f-equiv)
  
\end{code}

We define the type of rigid N+1-algebras, characterize the identity type.

\begin{code}

Rigid-N+1-Algebra : (𝓤 : Universe) → (𝓤 ⁺) ̇
Rigid-N+1-Algebra 𝓤 = Σ 𝓧 ꞉ N+1-Algebra 𝓤 , is-contr (𝓧 ≅N+1 𝓧)

Rigid-N+1-Algebra-＝-characterization
 : ((𝓧 , contr₁) : Rigid-N+1-Algebra 𝓤) ((𝓨 , contr₂) : Rigid-N+1-Algebra 𝓤)
 → ((𝓧 , contr₁) ＝ (𝓨 , contr₂)) ≃ (𝓧 ≅N+1 𝓨)
Rigid-N+1-Algebra-＝-characterization {𝓤} (𝓧 , contr₁) (𝓨 , contr₂)
 = ≃-comp I (N+1-Algebra-＝-characterization 𝓤 𝓧 𝓨)
 where
  I : ((𝓧 , contr₁) ＝ (𝓨 , contr₂)) ≃ (𝓧 ＝ 𝓨)
  I = ≃-sym (to-subtype-＝-≃ (λ - → being-singleton-is-prop fe))

\end{code}

We show that the point point-N+1 is rigid and that rigidity is closed under the
endomap succ-N+1.

\begin{code}

module _ {𝓤 : Universe} where

 point-N+1-map : point-N+1 𝓤 →N+1 point-N+1 𝓤
 point-N+1-map = (id , 𝟙-is-prop ⋆ ⋆ , (λ - → 𝟙-is-prop ⋆ ⋆))

 point-N+1-automorphism : point-N+1 𝓤 ≅N+1 point-N+1 𝓤
 point-N+1-automorphism = (point-N+1-map , id-is-equiv 𝟙)

 point-N+1-is-rigid : is-contr (point-N+1 𝓤 ≅N+1 point-N+1 𝓤)
 point-N+1-is-rigid
  = (point-N+1-automorphism , I)
  where
   I : is-central (point-N+1 𝓤 ≅N+1 point-N+1 𝓤) point-N+1-automorphism
   I ((f , f-point , f-comm) , f-equiv)
    = to-subtype-＝ (λ (- , _) → being-equiv-is-prop fe' -)
       (⌜ (→N+1-＝-characterization 𝓤 (point-N+1 𝓤) (point-N+1 𝓤) point-N+1-map
            ((f , f-point , f-comm))) ⌝⁻¹
       ((λ _ → 𝟙-is-prop ⋆ ⋆)
         , 𝟙-is-set (𝟙-is-prop ⋆ ⋆) (𝟙-is-prop ⋆ ⋆ ∙ f-point)
         , dfunext fe (λ - → 𝟙-is-set (𝟙-is-prop ⋆ ⋆) (𝟙-is-prop ⋆ ⋆ ∙ f-comm -))))

 rigid-point-N+1 : Rigid-N+1-Algebra 𝓤
 rigid-point-N+1 = (point-N+1 𝓤 , point-N+1-is-rigid)

 succ-N+1-is-rigid : (𝓧 : N+1-Algebra 𝓤)
                   → is-contr (𝓧 ≅N+1 𝓧)
                   → is-contr (succ-N+1 𝓤 𝓧 ≅N+1 succ-N+1 𝓤 𝓧)
 succ-N+1-is-rigid 𝓧@(X , x₀ , s) auto-X-contr
  = (((id , refl , ∼-refl) , id-is-equiv (X + 𝟙)) , auto-succX-contr)
  where
   auto-X-prop : is-prop (𝓧 ≅N+1 𝓧)
   auto-X-prop = singletons-are-props auto-X-contr
   auto-succX-contr
    : is-central (succ-N+1 𝓤 (X , x₀ , s) ≅N+1 succ-N+1 𝓤 (X , x₀ , s))
                 ((id , refl , (λ x → refl)) , id-is-equiv (X + 𝟙))
   auto-succX-contr (𝓯@(f , f-point , f-comm) , f-equiv)
    = (to-subtype-＝ (λ (- , _) → being-equiv-is-prop fe' -)
        (→N+1-＝-char-backward 𝓤 (succ-N+1 𝓤 𝓧) (succ-N+1 𝓤 𝓧)
         𝓯 (id , refl , ∼-refl) (f∼id , refl , dfunext fe H))) ⁻¹
    where
     open succ-data 𝓤 X x₀ s
     f-lc = equivs-are-lc f f-equiv
     open succ-lc 𝓤 𝓧 𝓧 𝓯 f-lc
     succ-lc＝id : succ-lc-→N+1 ＝ (id , refl , ∼-refl)
     succ-lc＝id = ap pr₁ (auto-X-prop (succ-lc-→N+1 , succ-lc-is-equiv f-equiv)
                          ((id , refl , ∼-refl) , id-is-equiv X))
     succ-lc∼id : succ-lc-map ∼ id
     succ-lc∼id
      = pr₁ (→N+1-＝-char-foreward 𝓤 𝓧 𝓧 succ-lc-→N+1 (id , refl , ∼-refl) succ-lc＝id)
     succ-lc-point＝succ-lc∼id : succ-lc-point ＝ succ-lc∼id x₀ 
     succ-lc-point＝succ-lc∼id = pr₁ (pr₂ (→N+1-＝-char-foreward 𝓤 𝓧 𝓧 succ-lc-→N+1
                                            (id , refl , ∼-refl) succ-lc＝id))
     suc-lc-comm∙suc-lc∼id＝suc-lc-id
      : ∼-trans succ-lc-comm (∼-ap-∘ s succ-lc∼id) ＝ succ-lc∼id ∘ s
     suc-lc-comm∙suc-lc∼id＝suc-lc-id
      = pr₂ (pr₂ (→N+1-＝-char-foreward 𝓤 𝓧 𝓧 succ-lc-→N+1
                   (id , refl , ∼-refl) succ-lc＝id))
     f∼id : f ∼ id
     f∼id (inl x) = f (inl x)                ＝⟨ succ-lc∼ x ⟩
                    inl (succ-lc-map x)      ＝⟨ ap inl (succ-lc∼id x) ⟩
                    inl x                    ∎
     f∼id (inr ⋆) = f-point
     H : ∼-trans f-comm (∼-ap-∘ s+ f∼id) ∼ f∼id ∘ s+
     H (inl x) =
      f-comm (inl x) ∙ ap s+ (f∼id (inl x))                                    ＝⟨refl⟩
      f-comm (inl x) ∙ ap s+ (succ-lc∼ x ∙ ap inl (succ-lc∼id x))              ＝⟨ I ⟩
      f-comm (inl x) ∙ ap s+ (succ-lc∼ x) ∙ ap s+ (ap inl (succ-lc∼id x))      ＝⟨ II ⟩
      f-comm (inl x) ∙ ap s+ (succ-lc∼ x) ∙ ap (s+ ∘ inl) (succ-lc∼id x)       ＝⟨ III ⟩
      succ-lc∼ (s x) ∙ ap inl (succ-lc-comm x) ∙ ap (inl ∘ s) (succ-lc∼id x)   ＝⟨ IV ⟩
      succ-lc∼ (s x) ∙ ap inl (succ-lc-comm x) ∙ ap inl (ap s (succ-lc∼id x))  ＝⟨ V ⟩
      succ-lc∼ (s x) ∙ (ap inl (succ-lc-comm x) ∙ ap inl (ap s (succ-lc∼id x)))＝⟨ VI ⟩
      succ-lc∼ (s x) ∙ ap inl (succ-lc-comm x ∙ ap s (succ-lc∼id x))           ＝⟨ VII ⟩
      succ-lc∼ (s x) ∙ ap inl (succ-lc∼id (s x))                               ＝⟨refl⟩
      f∼id (inl (s x))                                                         ＝⟨refl⟩
      f∼id (s+ (inl x))                                                        ∎
       where
        I = ap (f-comm (inl x) ∙_) (ap-∙ s+ (succ-lc∼ x) (ap inl (succ-lc∼id x))) ∙
            (∙assoc (f-comm (inl x)) (ap s+ (succ-lc∼ x))
                    (ap s+ (ap inl (succ-lc∼id x))) ⁻¹)
        II = ap (f-comm (inl x) ∙ ap s+ (succ-lc∼ x) ∙_)
                (ap-ap inl s+ (succ-lc∼id x))
        III = ap (_∙ ap (inl ∘ s) (succ-lc∼id x)) (succ-lc-comm-lemma x ⁻¹)
        IV = ap (succ-lc∼ (s x) ∙ ap inl (succ-lc-comm x) ∙_)
                (ap-ap s inl (succ-lc∼id x) ⁻¹)
        V = ∙assoc (succ-lc∼ (s x)) (ap inl (succ-lc-comm x))
                   (ap inl (ap s (succ-lc∼id x)))
        VI = ap (succ-lc∼ (s x) ∙_)
                (ap-∙ inl (succ-lc-comm x) (ap s (succ-lc∼id x)) ⁻¹)
        VII = ap (succ-lc∼ (s x) ∙_)
                 (ap (ap inl) (happly suc-lc-comm∙suc-lc∼id＝suc-lc-id x))
     H (inr ⋆)
      = f-comm (inr ⋆) ∙ ap s+ (f∼id (inr ⋆))                           ＝⟨ I ⟩
        succ-lc∼ x₀ ∙ succ-lc∼ x₀ ⁻¹ ∙ (f-comm (inr ⋆) ∙ ap s+ f-point) ＝⟨ II ⟩
        succ-lc∼ x₀ ∙ (succ-lc∼ x₀ ⁻¹ ∙ f-comm (inr ⋆) ∙ ap s+ f-point) ＝⟨ III ⟩
        succ-lc∼ x₀ ∙ ap inl succ-lc-point                              ＝⟨ IV ⟩
        succ-lc∼ x₀ ∙ ap inl (succ-lc∼id x₀)                            ＝⟨refl⟩
        f∼id (inl x₀)                                                   ＝⟨refl⟩
        f∼id (s+ (inr ⋆))                                               ∎  
      where
       I = refl-left-neutral ⁻¹ ∙
           ap (_∙ (f-comm (inr ⋆) ∙ ap s+ f-point)) (right-inverse (succ-lc∼ x₀))
       II = ∙assoc (succ-lc∼ x₀) (succ-lc∼ x₀ ⁻¹) (f-comm (inr ⋆) ∙ ap s+ f-point) ∙
            ap (succ-lc∼ x₀ ∙_)
               (∙assoc (succ-lc∼ x₀ ⁻¹) (f-comm (inr ⋆)) (ap s+ f-point) ⁻¹)
       III = ap (succ-lc∼ x₀ ∙_)
                (inl-lc-is-section (succ-lc∼ x₀ ⁻¹ ∙ f-comm (inr ⋆) ∙ ap s+ f-point)⁻¹)
       IV = ap (λ - → succ-lc∼ x₀ ∙ ap inl -) succ-lc-point＝succ-lc∼id
        
 rigid-succ-N+1 : Rigid-N+1-Algebra 𝓤 → Rigid-N+1-Algebra 𝓤
 rigid-succ-N+1 (𝓧 , 𝓧-rigid) = (succ-N+1 𝓤 𝓧 , succ-N+1-is-rigid 𝓧 𝓧-rigid)

\end{code}

We use the univalent characterization to show that the type of rigid N+1-Algebras is
a set.

\begin{code}

 Rigid-N+1-Algebra-is-set : is-set (Rigid-N+1-Algebra 𝓤)
 Rigid-N+1-Algebra-is-set {(𝓧 , 𝓧-rigid)} {(𝓨 , 𝓨-rigid)} p q
  = ap-right-inverse' q II ∙ refl-left-neutral
  where
   e = Rigid-N+1-Algebra-＝-characterization (𝓧 , 𝓧-rigid) (𝓧 , 𝓧-rigid)
   I : ⌜ e ⌝ (p ∙ q ⁻¹) ＝ ⌜ e ⌝ refl
   I = singletons-are-props 𝓧-rigid (⌜ e ⌝ (p ∙ q ⁻¹)) (⌜ e ⌝ refl)
   II : p ∙ q ⁻¹ ＝ refl
   II = p ∙ q ⁻¹                         ＝⟨ III ⟩
        ⌜ e ⌝⁻¹ (⌜ e ⌝ (p ∙ q ⁻¹))       ＝⟨ IV ⟩
        ⌜ e ⌝⁻¹ (⌜ e ⌝ refl)             ＝⟨ V ⟩
        refl                             ∎
    where
     III = inverses-are-retractions' e (p ∙ q ⁻¹) ⁻¹
     IV = ap ⌜ e ⌝⁻¹ I
     V = inverses-are-retractions' e refl

\end{code}

We show that the operations on rigid N+1-Algebras maintain their disjointness.

\begin{code}

 rigid-point-is-not-succ : (𝓧 : Rigid-N+1-Algebra 𝓤)
                         → ¬ (rigid-succ-N+1 𝓧 ＝ rigid-point-N+1)
 rigid-point-is-not-succ (𝓧 , 𝓧-rigid) p = point-is-not-succ-N+1 𝓤 𝓧 e
  where
   e : succ-N+1 𝓤 𝓧 ＝ point-N+1 𝓤
   e = ⌜ ≃-comp
          (Rigid-N+1-Algebra-＝-characterization
            (rigid-succ-N+1 (𝓧 , 𝓧-rigid)) rigid-point-N+1)
          (≃-sym (N+1-Algebra-＝-characterization 𝓤 (succ-N+1 𝓤 𝓧) (point-N+1 𝓤))) ⌝ p

\end{code}

Finally, we show that injectivity with respect to ≅N+1 can be upgraded, via the
univalent characterization, to an identification.

\begin{code}

 rigid-succ-injective : (𝓧 𝓨 : Rigid-N+1-Algebra 𝓤)
                      → rigid-succ-N+1 𝓧 ＝ rigid-succ-N+1 𝓨
                      → 𝓧 ＝ 𝓨
 rigid-succ-injective (𝓧 , 𝓧-rigid) (𝓨 , 𝓨-rigid) p
  = ⌜ Rigid-N+1-Algebra-＝-characterization (𝓧 , 𝓧-rigid) (𝓨 , 𝓨-rigid) ⌝⁻¹ e
  where
   e : 𝓧 ≅N+1 𝓨
   e = succ-injective-N+1 𝓤 𝓧 𝓨
        (⌜ Rigid-N+1-Algebra-＝-characterization (rigid-succ-N+1 (𝓧 , 𝓧-rigid))
                                                 (rigid-succ-N+1 (𝓨 , 𝓨-rigid)) ⌝ p)

\end{code}

Thus, Rigid-N+1-Algebra is an example of a dedekind infinite set.

\begin{code}

 Rigid-N+1-Algebra-is-dedekind-infinite
  : is-dedekind-infinite-set (Rigid-N+1-Algebra 𝓤)
 Rigid-N+1-Algebra-is-dedekind-infinite 
  = record{is-set-Inf = Rigid-N+1-Algebra-is-set;
           el-Inf = rigid-point-N+1;
           map-Inf = rigid-succ-N+1;
           map-inj = rigid-succ-injective;
           el-not-img = rigid-point-is-not-succ}

\end{code}
