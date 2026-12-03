import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14299
def cn : Cut := ⟨14299,[(62489100142917890,63078619955586927),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-7265432098855454,-7130887059987761),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨26756236018460705,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨42798690268599688,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨2502667750867541,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14299
