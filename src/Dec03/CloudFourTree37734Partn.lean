import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37734
def cn : Cut := ⟨37734,[(61899580330248853,62489100142917890),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(7139204082599604,7309185132185309),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
def fn : AnnotatedLeaf := [⟨⟨19225970989335070,[0, 9, 2, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨16410052015236974,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13316829817526992,[6, 12, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨7077912965307100,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6878139697787133,[0, 9, 7, 2, 8, 3, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6079310063028316,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3069378489706351,[0, 7, 2, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37734
