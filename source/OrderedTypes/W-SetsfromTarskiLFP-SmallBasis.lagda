Ian Ray. December 25 2026.

We construct W-sets from a pre-fixed point principle. 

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
open import UF.Base
open import UF.Equiv
open import UF.EquivalenceExamples
open import UF.Logic
open import UF.Powerset-MultiUniverse
open import UF.Sets
open import UF.Sets-Properties
open import UF.Subsingletons-FunExt
open import UF.Subsingletons-Properties
open import UF.SubtypeClassifier

open AllCombinators pt fe
open PropositionalTruncation pt hiding (_∨_)

\end{code}

TODO: Check for unused imports.

We want to have the monotone operator least pre-fixed point theorem as a
general assumption.

\begin{code}

module _ {𝓣 : Universe} {X : 𝓤 ̇}
         (f : 𝓟 {𝓣} X → 𝓟 {𝓣} X)
         (f-mono : (S T : 𝓟 {𝓣} X) → S ⊆ T → f S ⊆ f T)
       where

 has-least-pre-fixed-point : 𝓤 ⊔ (𝓣 ⁺) ̇
 has-least-pre-fixed-point =
  Σ S ꞉ 𝓟 {𝓣} X , (f S ⊆ S) × ((T : 𝓟 {𝓣} X) → f T ⊆ T → S ⊆ T)

TarskiLPFP-MonOp : (𝓣 𝓤 : Universe) → (𝓤 ⊔ 𝓣)⁺ ̇
TarskiLPFP-MonOp 𝓣 𝓤
 = (X : 𝓤 ̇) (f : 𝓟 {𝓣} X → 𝓟 {𝓣} X)
   (f-mono : (S T : 𝓟 {𝓣} X) → S ⊆ T → f S ⊆ f T)
 → has-least-pre-fixed-point f f-mono

\end{code}

Note: we may not need B to be set valued for prop induction, but maybe for
recursion...?

\begin{code}

module _ (A : 𝓤 ̇) (B : A → 𝓣 ̇)
         (A-set : is-set A) {- (B-set : (x : A) → is-set (B x)) -}
       where

 Branch : A → 𝓤 ̇
 Branch a = Σ p ꞉ (ℕ → A) , p 0 ＝ a

 Bundle : A → (𝓤 ⊔ 𝓣)⁺ ̇
 Bundle a = 𝓟 {𝓤 ⊔ 𝓣} (Branch a)

 Tree : (𝓤 ⊔ 𝓣)⁺ ̇
 Tree = Σ a ꞉ A , Bundle a

 Tree-is-set : is-set Tree
 Tree-is-set = Σ-is-set A-set (λ _ → powersets-are-sets'' fe fe pe)

 root : Tree → A
 root = pr₁

 bundle : (t : Tree) → Bundle (root t)
 bundle = pr₂

 bundle-ext : (a : A) (f : B a → Tree)
            → Bundle a
 bundle-ext a f (p , _)
  = Ǝ b ꞉ B a , Σ 𝓺@(q , _) ꞉ Branch (root (f b)) ,
     (𝓺 ∈ bundle (f b)) × ((x : ℕ) → p (succ x) ＝ q x)

 sup-Tree : (a : A) (f : B a → Tree) → Tree
 sup-Tree a f = (a , bundle-ext a f)

\end{code}

We consider the identity type on Tree.

\begin{code}

 tr-Bundle : {a a' : A}
           → a ＝ a'
           → Bundle a
           → Bundle a'
 tr-Bundle p S = transport (Bundle) p S

 tr-Forest : {a a' : A}
           → a ＝ a'
           → (B a → Tree)
           → B a' → Tree
 tr-Forest p f = transport (λ - → B - → Tree) p f

 tr-Bundle-ext : (a a' : A) (f : B a → Tree)
               → (p : a ＝ a')
               → tr-Bundle p (bundle-ext a f) ＝ bundle-ext a' (tr-Forest p f)
 tr-Bundle-ext a a' f refl = refl

 ＝-Tree-char
  : (t@(a , S) t'@(a' , S') : Tree)
  → (t ＝ t')
  ≃ (Σ p ꞉ (a ＝ a') , (tr-Bundle p S ⊆ S') × (S' ⊆ tr-Bundle p S))
 ＝-Tree-char t@(a , S) t'@(a' , S') = I
  where
   I = (t ＝ t')                                ≃⟨ Σ-＝-≃ ⟩
       (Σ p ꞉ (a ＝ a') , tr-Bundle p S ＝ S')  ≃⟨ Σ-cong II ⟩
       _  ■
    where
     II : (p : a ＝ a')
        → (tr-Bundle p S ＝ S') ≃ ((tr-Bundle p S ⊆ S') × (S' ⊆ tr-Bundle p S))
     II p = logically-equivalent-props-are-equivalent
             (powersets-are-sets'' fe fe pe)
             (×-is-prop (Π₂-is-prop fe (λ - _ → holds-is-prop (S' -)))
              (Π₂-is-prop fe (λ - _ → holds-is-prop (tr-Bundle p S -))))
             (λ - → (transport (tr-Bundle p S ⊆_) - (⊆-refl (tr-Bundle p S)) ,
                    transport (_⊆ tr-Bundle p S) - (⊆-refl (tr-Bundle p S))))
             (λ (c₁ , c₂) → subset-extensionality'' pe fe fe c₁ c₂)

 ＝-Tree-char-foreward
  : (t@(a , S) t'@(a' , S') : Tree)
  → t ＝ t'
  → Σ p ꞉ (a ＝ a') , (tr-Bundle p S ⊆ S') × (S' ⊆ tr-Bundle p S)
 ＝-Tree-char-foreward t t' = ⌜ (＝-Tree-char t t') ⌝

\end{code}

We *may* need some kind of injectivity for sup-Tree...

\begin{code}

 sup-Tree-injectivity : (a a' : A) (f : B a → Tree) (f' : B a' → Tree)
                      → sup-Tree a f ＝ sup-Tree a' f'
                      → Σ p ꞉ (a ＝ a') , tr-Forest p f ∼ f'
 sup-Tree-injectivity a a' f f' supaf＝supa'f' = {!!}

\end{code}

Now we define a monotone map on trees inspired by the sup constructor.

\begin{code}

 W-constr : 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree → 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree
 W-constr S t
  = Ǝ a ꞉ A , Σ f ꞉ (B a → Tree) , ((b : B a) → f b ∈ S) × (sup-Tree a f ＝ t)

 W-constr-monotone : (S T : 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree)
                   → S ⊆ T
                   → W-constr S ⊆ W-constr T
 W-constr-monotone S T S⊆T t
  = ∥∥Ω-rec {_} {_} {_} {W-constr T t}
     (λ (a , f , f∈S , -) → ∣ (a , f , (λ b → S⊆T (f b) (f∈S b)) , -) ∣)

 module W-set-LPFP (lpfp : TarskiLPFP-MonOp ((𝓤 ⊔ 𝓣)⁺) ((𝓤 ⊔ 𝓣)⁺)) where

  W-has-lpfp : has-least-pre-fixed-point W-constr W-constr-monotone
  W-has-lpfp = lpfp Tree W-constr W-constr-monotone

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
                           → sup-Tree a f ∈ W-point
  W-point-closed-under-sup a f f∈W-point
   = W-pre-fixed (sup-Tree a f) ∣ (a , f , f∈W-point , refl) ∣

\end{code}

We now define the 𝕎-set on A and B.

\begin{code}

  𝕎-lpfp : (𝓤 ⊔ 𝓣)⁺ ̇
  𝕎-lpfp = 𝕋 W-point

  𝕎-is-set : is-set 𝕎-lpfp
  𝕎-is-set = Σ-is-set Tree-is-set
              (λ - → props-are-sets (holds-is-prop (W-point -)))

  sup : (a : A) (f : B a → 𝕎-lpfp) → 𝕎-lpfp
  sup a f
   = (sup-Tree a (𝕋-to-carrier W-point ∘ f) ,
      W-point-closed-under-sup a (𝕋-to-carrier W-point ∘ f)
                                 (𝕋-to-membership W-point ∘ f))

\end{code}

We now work towards a propositional induction principle for 𝕎-lpfp, but notice
the motive will be something of the form (P : 𝕎-lpfp → Ω). That is, a subset of
𝓟 𝕎-lpfp. Currently, we only have initiality for W-point relative to 𝓟 Tree.
Thus, we need some lemmas to mediate between subsets of Tree and of 𝕎-lpfp.

\begin{code}

  canonical-subset : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp → 𝓟 {(𝓤 ⊔ 𝓣)⁺} Tree
  canonical-subset S t = Ǝ w ꞉ t ∈ W-point , (t , w) ∈ S

  canonical-subset⊆W-point : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp)
                           → canonical-subset S ⊆ W-point
  canonical-subset⊆W-point S 𝕥 = ∥∥Ω-rec {_} {_} {_} {W-point 𝕥} pr₁

  map∈W-point : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp) (a : A)
              → (f : B a → Tree)
              → ((b : B a) → f b ∈ canonical-subset S)
              → (b : B a) → f b ∈ W-point
  map∈W-point S a f f∈canS b = canonical-subset⊆W-point S (f b) (f∈canS b)

  map-Tree-to-𝕎 : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp) (a : A)
                → (f : B a → Tree)
                → ((b : B a) → f b ∈ canonical-subset S)
                → B a → 𝕎-lpfp
  map-Tree-to-𝕎 S a f f∈canS b = (f b , map∈W-point S a f f∈canS b)

  subset⊆canonical-subset : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp)
                          → ((t , w) : 𝕎-lpfp)
                          → (t , w) ∈ S
                          → t ∈ canonical-subset S
  subset⊆canonical-subset S (t , w) tw∈S = ∣ (w , tw∈S) ∣

  canonical-subset⊆subset : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp)
                          → ((t , w) : 𝕎-lpfp)
                          → t ∈ canonical-subset S
                          → (t , w) ∈ S
  canonical-subset⊆subset S (t , w)
   = ∥∥Ω-rec {_} {_} {_} {S ((t , w))}
      (λ (w , tw∈S) → transport (_∈ S)
        (to-subtype-＝ (λ - → holds-is-prop (W-point -)) refl) tw∈S)

  map∈subset : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp) (a : A) (f : B a → Tree)
             → (f∈canS : (b : B a) → f b ∈ canonical-subset S)
             → (b : B a) → map-Tree-to-𝕎 S a f f∈canS b ∈ S
  map∈subset S a f f∈canS b
   = canonical-subset⊆subset S (f b , map∈W-point S a f f∈canS b) (f∈canS b) 

{- TODO: Remove unneeded things or relegate them to observations... -}

  canonical-subset-sup
   : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp)
   → ((a : A) (f : B a → 𝕎-lpfp) → ((b : B a) → f b ∈ S) → sup a f ∈ S)
   → (a : A) (f : B a → Tree)
   → ((b : B a) → f b ∈ canonical-subset S)
   → sup-Tree a f ∈ canonical-subset S
  canonical-subset-sup S IH a f f∈canS = ∣ (I , II) ∣
   where
    I : W-point (sup-Tree a f) holds
    I = W-point-closed-under-sup a f (map∈W-point S a f f∈canS)
    II : (sup-Tree a f , I) ∈ S
    II = IH a (map-Tree-to-𝕎 S a f f∈canS) (map∈subset S a f f∈canS) 

  canonical-subset-pre-fixed
   : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp)
   → ((a : A) (f : B a → 𝕎-lpfp) → ((b : B a) → f b ∈ S) → sup a f ∈ S)
   → W-constr (canonical-subset S) ⊆ canonical-subset S
  canonical-subset-pre-fixed S IH t
   = ∥∥Ω-rec {_} {_} {_} {canonical-subset S t} I
   where
    I : Σ a ꞉ A , Σ f ꞉ (B a → Tree) ,
         ((b : B a) → f b ∈ canonical-subset S) × (sup-Tree a f ＝ t)
      → t ∈ canonical-subset S
    I (a , f , f∈canS , supaf＝t)
     = subset⊆canonical-subset S
        (t , transport (_∈ W-point) supaf＝t
         (W-point-closed-under-sup a f (map∈W-point S a f f∈canS)))
        (transport (_∈ S) (to-subtype-＝ (holds-is-prop ∘ W-point) supaf＝t)
         (IH a (map-Tree-to-𝕎 S a f f∈canS) (map∈subset S a f f∈canS)))

  W-point⊆canonical-subset
   : (S : 𝓟 {(𝓤 ⊔ 𝓣)⁺} 𝕎-lpfp)
   → ((a : A) (f : B a → 𝕎-lpfp) → ((b : B a) → f b ∈ S) → sup a f ∈ S)
   → W-point ⊆ canonical-subset S
  W-point⊆canonical-subset S IH
   = W-least (canonical-subset S) (canonical-subset-pre-fixed S IH)

\end{code}

We now state and prove the propositional induction principle.

\begin{code}

  𝕎-prop-induction-lpfp
   : (P : 𝕎-lpfp → Ω ((𝓤 ⊔ 𝓣)⁺))
   → ((a : A) (f : B a → 𝕎-lpfp) → ((b : B a) → f b ∈ P) → sup a f ∈ P)
   → (t : 𝕎-lpfp) → t ∈ P
  𝕎-prop-induction-lpfp P IH 𝕥@(t , w)
   = canonical-subset⊆subset P 𝕥 (W-point⊆canonical-subset P IH t w)

  𝕎-canonical-forms : (t : 𝕎-lpfp)
                    → (Ǝ a ꞉ A , Σ f ꞉ (B a → 𝕎-lpfp) , sup a f ＝ t) holds
  𝕎-canonical-forms
   = 𝕎-prop-induction-lpfp (λ - → Ǝ a ꞉ A , Σ f ꞉ (B a → 𝕎-lpfp) , sup a f ＝ -)
      (λ a f _ → ∣ (a , f , refl) ∣)

  𝕎-injectivity₁ : {a a' : A} {f : B a → 𝕎-lpfp} {f' : B a' → 𝕎-lpfp}
                 → sup a f ＝ sup a' f'
                 → a ＝ a'
  𝕎-injectivity₁ p = ap (pr₁ ∘ pr₁) p

{- TODO: Characterize identification so some form of injectivity makes sense 

  𝕎-injectivity₂ : {a a' : A} {f : B a → 𝕎-lpfp} {f' : B a' → 𝕎-lpfp}
                 → sup a f ＝ sup a' f'
                 → {!!}
  𝕎-injectivity₂ p = {!!} -}
