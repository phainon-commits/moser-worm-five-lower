import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23108
def cn000 : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨24956389948833536,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1162404264215808,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12741720115508480,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13759083076540928,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨374853384781568,[1, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9355363294592000,[12, 0, 8, 2, 5, 10, 1, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨295975726537984,[2, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨9411804226917632,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)) .done))
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨31198044749485707,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19499655945401812,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6094442203457089,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4692854494006620,[0, 8, 2, 5, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4035513055025548,[0, 9, 8, 2, 5, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3998438952951667,[0, 2, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2538644637599493,[0, 2, 5, 10, 3, 1, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn00 : WormCoverage.split cn00.box 7 (2039772595028458) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 7 (2039772595028458) splitn00 arean000 arean001
def cn01 : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨24956389948833536,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1162404264215808,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12741720115508480,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13759083076540928,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨374853384781568,[1, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9355363294592000,[12, 0, 8, 2, 5, 10, 1, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨295975726537984,[2, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨9411804226917632,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (6119317785085375) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (6119317785085375) splitn0 arean00 arean01
def cn1 : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨24956389948833536,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1162404264215808,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12741720115508480,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13759083076540928,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨374853384781568,[1, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9355363294592000,[12, 0, 8, 2, 5, 10, 1, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨295975726537984,[2, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨9411804226917632,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨23108,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16998104958570488) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16998104958570488) splitn arean0 arean1
end FifthStrict.CloudFourTree23108
