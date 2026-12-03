import Cloud.Late.Archive113
import Cloud.LateCap.B2d3c27714075eaea56
import Cloud.LateCap.Bf2bcb34b605ebe626c
import Cloud.LateTail.Partial10P0768Hole0013
namespace FifthStrict.CloudLateUnion.Small0768H0013
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0013.open0000 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0013.open0001 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole13 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0013.reaches ⟨h.1,h.2.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0013.open0002 FifthStrict.CloudLateCap.B2d3c27714075eaea56.b (by decide +kernel) FifthStrict.CloudLateCap.B2d3c27714075eaea56.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0013.open0003 FifthStrict.CloudLateCap.Bf2bcb34b605ebe626c.b (by decide +kernel) FifthStrict.CloudLateCap.Bf2bcb34b605ebe626c.reaches),True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0013
