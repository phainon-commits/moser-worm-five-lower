import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37080
def cn00 : Cut := ⟨37080,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨30265321202193152,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨6954146014273280,[3, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5758694814541312,[0, 9, 8, 1, 6]⟩,.terminal⟩,⟨⟨4976897722891008,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7098038813615872,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17004495470413312,[6, 12, 0, 9, 7, 2, 8, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨37080,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨30265321202193152,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨6954146014273280,[3, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5758694814541312,[0, 9, 8, 1, 6]⟩,.terminal⟩,⟨⟨4976897722891008,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7098038813615872,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17004495470413312,[6, 12, 0, 9, 7, 2, 8, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨37080,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨36841196223504037,[6, 12, 0, 9, 7, 2, 8, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18190611604744640,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4459109679142482,[0, 9, 7, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4134405929819983,[0, 9, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3089408490857418,[0, 9, 7, 2, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2935976878760566,[0, 9, 7, 8, 1, 3, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1839811512570783,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨567073718528027,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨37080,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (2379734694199868) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (2379734694199868) splitn01 arean010 arean011
def cn0 : Cut := ⟨37080,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2039772595028458) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2039772595028458) splitn0 arean00 arean01
def cn1 : Cut := ⟨37080,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨30265321202193152,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨6954146014273280,[3, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5758694814541312,[0, 9, 8, 1, 6]⟩,.terminal⟩,⟨⟨4976897722891008,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7098038813615872,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17004495470413312,[6, 12, 0, 9, 7, 2, 8, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨37080,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 1 (210458573122846097) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (210458573122846097) splitn arean0 arean1
end FifthStrict.CloudFourTree37080
