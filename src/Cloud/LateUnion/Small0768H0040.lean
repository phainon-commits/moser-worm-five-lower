import Cloud.Late.Archive113
import Cloud.LateCap.B2d5052139db65176bb
import Cloud.LateCap.Baaa3ffbf97eff4eaa0
import Cloud.LateCap.Bc4754e788bf6dbe966
import Cloud.LateTail.Partial10P0768Hole0040
namespace FifthStrict.CloudLateUnion.Small0768H0040
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0001 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0003 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0004 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0005 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole40 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.reaches ⟨(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0000 FifthStrict.CloudLateCap.Baaa3ffbf97eff4eaa0.b (by decide +kernel) FifthStrict.CloudLateCap.Baaa3ffbf97eff4eaa0.reaches),h.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0002 FifthStrict.CloudLateCap.B2d5052139db65176bb.b (by decide +kernel) FifthStrict.CloudLateCap.B2d5052139db65176bb.reaches),h.2.1,h.2.2.1,h.2.2.2.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0040.open0006 FifthStrict.CloudLateCap.Bc4754e788bf6dbe966.b (by decide +kernel) FifthStrict.CloudLateCap.Bc4754e788bf6dbe966.reaches),True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0040
