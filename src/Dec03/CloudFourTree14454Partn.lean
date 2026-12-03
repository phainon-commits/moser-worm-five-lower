import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14454
def cn : Cut := ⟨14454,[(62489100142917890,63078619955586927),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨15627966575326647,[0, 2, 10, 1, 3, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10379703162696309,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14136042121175430,[0, 9, 8, 10, 1, 3, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6131770220040657,[0, 9, 2, 10, 1, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25782111958688891,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14454
