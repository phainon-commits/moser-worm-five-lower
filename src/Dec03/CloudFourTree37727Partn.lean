import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37727
def cn : Cut := ⟨37727,[(61899580330248853,62489100142917890),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7139204082599604,7309185132185309),(-8745427526400083,-8610882487532389),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
def fn : AnnotatedLeaf := [⟨⟨19598388000711393,[0, 9, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15806523137929108,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11768509628521238,[0, 9, 7, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7892825884595908,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7179668010904973,[0, 9, 7, 2, 8, 3, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6548814505242444,[0, 9, 7, 2, 1, 3, 11, 6, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3262864870022872,[0, 7, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37727
