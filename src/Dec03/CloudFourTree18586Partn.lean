import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18586
def cn : Cut := ⟨18586,[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(10878787173485113,11558711371827932),(-11301783264886261,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨45581786022821074,[0, 9, 2, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26475808015106861,[0, 6, 7, 3, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree18586
