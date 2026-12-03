import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35833
def cn : Cut := ⟨35833,[(62489100142917890,63668139768255964),(86659412462348393,87543692181351948),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(5439393586742556,5779355685913965),(-10225422953944712,-9956332876209325),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨17952740771818768,[5, 10, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6878742370325504,[0, 9, 2, 10, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8129512755373898,[0, 9, 5, 10, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13666199730565564,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13395056155515284,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨814034495731283,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11221307758597632,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35833
