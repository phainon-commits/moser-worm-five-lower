import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14359
def cn : Cut := ⟨14359,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-7265432098855454,-6996342021120067),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨9400536512493721,[0, 2, 10, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨240765102210206,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8860138712508835,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3239593415218838,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24461613241329845,[2, 10, 1, 11, 6, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨25854947054166488,[0, 9, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14359
