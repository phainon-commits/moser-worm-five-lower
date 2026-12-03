import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09736
def cn : Cut := ⟨9736,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16544881156830394),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9624314901600614),(-2719696793371279,-38630076163733),(-3592581951132437,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨10420678666030427,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨1882638380073989,[2, 7, 1, 5, 4, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37155719075773145,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22598557916050373,[2, 7, 10, 1, 5, 4, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree09736
