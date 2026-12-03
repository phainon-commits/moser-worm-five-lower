import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37739
def cn : Cut := ⟨37739,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3979258735515997,4421398595017775),(-13598483966856393,-13258521867684984),(-7534522176590841,-7265432098855454),(-14278408165199213,-13938446066027803),(-9149062643003164,-8879972565267777),(-3399620991714099,-3059658892542689),(-1345450388676937,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨7964315100549613,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨6930710811548816,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2365374831680008,[4, 0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13389393437430219,[6, 2, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨17550819220830706,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19110872400762527,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4746108235126043,[2, 7, 10, 1, 11, 5, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37739
