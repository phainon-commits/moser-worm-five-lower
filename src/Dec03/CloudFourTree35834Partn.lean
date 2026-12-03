import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35834
def cn : Cut := ⟨35834,[(62489100142917890,63668139768255964),(86659412462348393,87543692181351948),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(5439393586742556,5779355685913965),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨21124979648047346,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34842058957532715,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11631808991135008,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4458746441212865,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35834
