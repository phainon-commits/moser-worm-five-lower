import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21947
def cn0 : Cut := ⟨21947,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5914272010542139,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3724222816758822,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45921553263780846,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16497545946846127,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21947,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2435067423424017,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18302711031290898,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5928475282902955,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26350804037663897,[0, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3346983081398978,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15693553181247187,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21947,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 0 (61310060517579817) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (61310060517579817) splitn arean0 arean1
end FifthStrict.CloudFourTree21947
