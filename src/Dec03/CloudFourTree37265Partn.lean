import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37265
def cn : Cut := ⟨37265,[(61899580330248853,62489100142917890),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7139204082599604,7309185132185309),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2932975382220528,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨211373386062887,[8, 1, 11, 4, 12, 0, 9, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨4986212569198922,[8, 10, 1, 11, 6, 12, 0, 7, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23043119582786136,[8, 1, 11, 6, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨40883913117659460,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37265
