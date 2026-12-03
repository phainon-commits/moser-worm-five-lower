import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14419
def cn : Cut := ⟨14419,[(61899580330248853,62489100142917890),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-8745427526400083,-8610882487532389),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨5792833629747562,[0, 2, 10, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨5872953964075055,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨5207863092346012,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23632559613525488,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨31551383738233817,[8, 10, 1, 11, 6, 12, 0, 9, 7]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)) .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14419
