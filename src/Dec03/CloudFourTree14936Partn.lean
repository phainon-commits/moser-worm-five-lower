import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14936
def cn : Cut := ⟨14936,[(61858469574247367,61887292611862537),(85730010373451121,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨21956881350580374,[0, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8144820318508166,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36212840653145773,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47378084300097,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5695673631393524,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14936
