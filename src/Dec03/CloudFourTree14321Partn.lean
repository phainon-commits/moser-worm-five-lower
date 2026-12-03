import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14321
def cn : Cut := ⟨14321,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-8879972565267777,-8610882487532389),(2889677842956982,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨14934850342883341,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2431192310131846,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨25750291253104148,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3950313245828016,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24990946885980583,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14321
