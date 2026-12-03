import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14424
def cn : Cut := ⟨14424,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-8879972565267777,-8610882487532389),(2889677842956982,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨25457186396888552,[2, 10, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨3683148114659758,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨18687529496161276,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24229730030218348,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14424
