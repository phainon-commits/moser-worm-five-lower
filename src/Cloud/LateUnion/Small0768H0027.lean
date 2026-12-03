import Cloud.Late.Archive113
import Cloud.LateCap.B3438b30dacbb5bacfd
import Cloud.LateCap.B34a5a573c1c0af2970
import Cloud.LateCap.Bbf31df255eecb0673a
import Cloud.LateCap.Bc0d5768226a4c75dcb
import Cloud.LateCap.Bd0afa74f8af25350d1
import Cloud.LateTail.Partial10P0768Hole0027
namespace FifthStrict.CloudLateUnion.Small0768H0027
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.open0001 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole27 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.reaches ⟨(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.open0000 FifthStrict.CloudLateCap.B3438b30dacbb5bacfd.b (by decide +kernel) FifthStrict.CloudLateCap.B3438b30dacbb5bacfd.reaches),h.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.open0002 FifthStrict.CloudLateCap.B34a5a573c1c0af2970.b (by decide +kernel) FifthStrict.CloudLateCap.B34a5a573c1c0af2970.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.open0003 FifthStrict.CloudLateCap.Bd0afa74f8af25350d1.b (by decide +kernel) FifthStrict.CloudLateCap.Bd0afa74f8af25350d1.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.open0004 FifthStrict.CloudLateCap.Bbf31df255eecb0673a.b (by decide +kernel) FifthStrict.CloudLateCap.Bbf31df255eecb0673a.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0027.open0005 FifthStrict.CloudLateCap.Bc0d5768226a4c75dcb.b (by decide +kernel) FifthStrict.CloudLateCap.Bc0d5768226a4c75dcb.reaches),True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0027
