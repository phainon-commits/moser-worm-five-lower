import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14357
def cn : Cut := ⟨14357,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-7265432098855454,-6996342021120067),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨4143698169971577,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨18764593849241147,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8458379787052137,[0, 9, 7, 8, 10, 3, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6769892089944324,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5452103315899645,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨28468926825819103,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14357
