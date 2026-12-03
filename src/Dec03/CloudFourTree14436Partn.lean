import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14436
def cn : Cut := ⟨14436,[(61899580330248853,62489100142917890),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6861796982252374,-6727251943384680),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨11838398545587312,[0, 9, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34313287578288255,[8, 10, 3, 6, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25905907914052368,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14436
