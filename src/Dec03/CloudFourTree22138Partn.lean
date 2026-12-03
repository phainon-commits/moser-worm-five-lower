import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22138
def cn : Cut := ⟨22138,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-10763603109415486,-10225422953944712),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨4575337069518113,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18764986149547684,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15999495890474174,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13537210944687744,[5, 1, 7, 12, 0, 9]⟩,.terminal⟩,⟨⟨19180563983700220,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (2,2) (.branch (1,3) .done .done) .done) .done) (.branch (1,3) (.branch (0,0) .done .done) .done))))))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22138
