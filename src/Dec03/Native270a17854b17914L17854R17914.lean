import Dec03.Native270a17854b17914L17854R17854
import Dec03.Native270a17854b17914L17855R17914
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17854_17914 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,14148475504056880),(-21757574346970227,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def tgb17854_17914 : Plan := .split 2 tgb17854_17854 tgb17855_17914
private theorem splitCertificate (a : Nat) (l r : Plan) (b bl br : Box)
    (hb : closedChildren b a = (bl,br))
    (hl : valid l bl = true) (hr : valid r br = true) :
    valid (.split a l r) b = true := by
  unfold valid
  rw [hb]
  exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem children : closedChildren bxb17854_17914 2 = (bxb17854_17854,bxb17855_17914) := by
  decide +kernel

theorem okb17854_17914 : valid tgb17854_17914 bxb17854_17914 = true :=
  splitCertificate 2 tgb17854_17854 tgb17855_17914 bxb17854_17914
    bxb17854_17854 bxb17855_17914 children okb17854_17854 okb17855_17914
end FifthStrict.Native270a17854b17914
