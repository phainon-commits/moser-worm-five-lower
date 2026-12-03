import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14456
def cn : Cut := ⟨14456,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4448273225759149,[0, 2, 10, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨25565691849346677,[2, 10, 1, 3, 6, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨42043628962822109,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14456
