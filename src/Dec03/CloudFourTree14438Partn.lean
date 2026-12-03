import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14438
def cn : Cut := ⟨14438,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨8768898098670216,[0, 7, 8, 10, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25158404580342,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16164913193009999,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨38839980694581571,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8258643647085805,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14438
