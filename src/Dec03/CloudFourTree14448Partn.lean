import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14448
def cn : Cut := ⟨14448,[(61310060517579817,61899580330248853),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-8879972565267777,-8610882487532389),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4756980856618257,[0, 2, 10, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨23968171388243633,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨5693988409052097,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨37638453384013946,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14448
