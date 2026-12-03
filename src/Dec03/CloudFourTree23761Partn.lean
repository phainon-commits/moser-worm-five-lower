import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23761
def cn : Cut := ⟨23761,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,4421398595017775),(-13598483966856393,-13258521867684984),(-7399977137723148,-7265432098855454),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-3399620991714099,-3059658892542689),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨25133469675600794,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16638010742636668,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16338085525576400,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7391725096355117,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2590001079550731,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2399547046459203,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1566754871749023,[0, 9, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree23761
