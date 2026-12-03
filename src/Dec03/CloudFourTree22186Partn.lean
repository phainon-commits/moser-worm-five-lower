import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22186
def cn0 : Cut := ⟨22186,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨12619502492050978,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5397928687373848,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5298141962155626,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨28920147371950527,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19821873524396955,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨22186,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨22186,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨119798200166050,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨12974068970752390,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15983322003014930,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21243813882844373,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21736590981150190,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨22186,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (6119317785085375) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (6119317785085375) splitn1 arean10 arean11
def cn : Cut := ⟨22186,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 3 (14278408165199210) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (14278408165199210) splitn arean0 arean1
end FifthStrict.CloudFourTree22186
