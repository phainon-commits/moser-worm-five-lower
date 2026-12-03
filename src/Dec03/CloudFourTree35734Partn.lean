import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35734
def cn : Cut := ⟨35734,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨1132775066004970,[0, 9, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21324045020587803,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13910589690043848,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11754812889424820,[0, 9, 8, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13365046473441496,[5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10570324898424996,[0, 9, 5, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)) .done))))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35734
