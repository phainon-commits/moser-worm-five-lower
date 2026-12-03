import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36558
def cn000 : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨20610973540005120,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5305452905778432,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16687071555626496,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20140220494587904,[3, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5917599988153088,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1055882296167680,[12, 0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨2340393257609216,[12, 0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
theorem splitn00 : WormCoverage.split cn00.box 4 (-6996342021120067) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 4 (-6996342021120067) splitn00 arean000 arean001
def cn01 : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨20610973540005120,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5305452905778432,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16687071555626496,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20140220494587904,[3, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5917599988153088,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1055882296167680,[12, 0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨2340393257609216,[12, 0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2039772595028458) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2039772595028458) splitn0 arean00 arean01
def cn1 : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨20610973540005120,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5305452905778432,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16687071555626496,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20140220494587904,[3, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5917599988153088,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1055882296167680,[12, 0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨2340393257609216,[12, 0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36558,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (6119317785085375) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (6119317785085375) splitn arean0 arean1
end FifthStrict.CloudFourTree36558
