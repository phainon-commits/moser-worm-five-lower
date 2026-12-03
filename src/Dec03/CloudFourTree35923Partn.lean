import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35923
def cn : Cut := ⟨35923,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(6799241983428195,7139204082599604),(-8879972565267777,-8610882487532389),(2379734694199868,2549715743785573),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨5018838806627415,[0, 9, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4255361287967428,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨16194568119383425,[0, 9, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7529105967534978,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨39059719856414687,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35923
