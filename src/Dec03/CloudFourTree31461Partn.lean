import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree31461
def cn : Cut := ⟨31461,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-7534522176590841,-6458161865649292),(1359848396685639,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨5709356441519108,[0, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨48330497697561796,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10225506155721996,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7792233743125034,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree31461
