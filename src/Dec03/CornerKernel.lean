import Dec03.FullHigh
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate MoserWorm.LowerBound.Certificate.Chord WormCoverage
namespace FifthStrict.CornerKernel

def collected (q : IPoly Coordinate) :=
  collect (sortSupports (fun i j => coordinateCode i ≤ coordinateCode j) q)

def reached (target : Int) (q grouped : IPoly Coordinate) (v : CornerProof.Vars) : Bool :=
  decide (target ≤ (Kernel.bound q v).lo) || decide (target ≤ (Kernel.bound grouped v).lo)

theorem reached_eq (target : Int) (q : IPoly Coordinate) (v : CornerProof.Vars) :
    reached target q (collected q) v = decide (target ≤ CornerProof.lower q v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [reached,collected,CornerProof.lower,Kernel.bound_eq,Bool.or_eq_true,decide_eq_true_eq,le_max_iff]
  exact or_comm

def run (target : Int) (q grouped : IPoly Coordinate) (v : CornerProof.Vars) : CornerProof.Search → Bool
  | .done => reached target q grouped v
  | .branch i l r => run target q grouped (CornerProof.pin v i false) l && run target q grouped (CornerProof.pin v i true) r

theorem run_eq (target : Int) (q : IPoly Coordinate) (v : CornerProof.Vars) (s : CornerProof.Search) :
    run target q (collected q) v s = CornerProof.run target q v s := by
  induction s generalizing v with
  | done => exact reached_eq _ _ _
  | branch i l r hl hr => simp [run,CornerProof.run,hl,hr]

def accepts (b : PlacementBox) (f : AnnotatedLeaf) (s : CornerProof.Search) : Bool :=
  let q := CornerProof.polynomial b f
  CornerGeometric.shape b f && run Historical.screenCutoff q (collected q) (liftedBox b) s

theorem accepts_eq (b : PlacementBox) (f : AnnotatedLeaf) (s : CornerProof.Search) :
    accepts b f s = CornerGeometric.accepts b f s := by simp [accepts,CornerGeometric.accepts,run_eq]

def rawCheck (f : AnnotatedLeaf) (s : CornerProof.Search) : Box → Bool
  | [a,b,c,d,e,g,h,i,j] => accepts (VerticalPairs.makeGrid a b c d e g h i j) f s
  | _ => false

theorem raw_eq (b : Box) (f : AnnotatedLeaf) (s : CornerProof.Search) :
    rawCheck f s b = CornerGeometric.rawCheck f s b := by
  unfold rawCheck CornerGeometric.rawCheck
  split <;> simp [accepts_eq]

theorem strict (b : Box) (f : AnnotatedLeaf) (s : CornerProof.Search) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (h : rawCheck f s b = true) (hit : inBox nativeReal (nativeCoord p) 0 b) : U4 < normArea5 p w :=
  (Historical.screen_above_exact _ le_rfl).trans_le
    (CornerGeometric.raw_lower _ _ _ _ _ ((raw_eq b f s).symm.trans h) hit)
#print axioms raw_eq
#print axioms strict
end FifthStrict.CornerKernel
