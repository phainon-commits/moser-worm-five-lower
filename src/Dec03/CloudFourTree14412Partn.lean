import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14412
def cn : Cut := ⟨14412,[(61899580330248853,62489100142917890),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨7562779994438377,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨18103093625522517,[8, 10, 3, 6, 12, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18384064271132501,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10273864392112648,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨17733791754721890,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14412
