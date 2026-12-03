import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23247
def cn00 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨16135623417267968,[9, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13509229402750208,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨13151042224371968,[11, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10464231090745088,[12, 0, 9, 7, 2, 10, 3, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9799945514971904,[4, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8997522387820800,[9, 2, 8, 10, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (7479166181771014) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (7479166181771014) splitn0 arean00 arean01
def cn10 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨16135623417267968,[9, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13509229402750208,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨13151042224371968,[11, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10464231090745088,[12, 0, 9, 7, 2, 10, 3, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9799945514971904,[4, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8997522387820800,[9, 2, 8, 10, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn1100 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def fn1100 : AnnotatedLeaf := [⟨⟨16135623417267968,[9, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13509229402750208,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨13151042224371968,[11, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10464231090745088,[12, 0, 9, 7, 2, 10, 3, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9799945514971904,[4, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8997522387820800,[9, 2, 8, 10, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1100 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done))
theorem checkn1100 : CornerKernel.rawCheck fn1100 tn1100 cn1100.box = true := by decide +kernel
theorem arean1100 : StrictCut cn1100 := physical cn1100 fn1100 tn1100 checkn1100
def cn1101 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def fn1101 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def tn1101 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done))))) .done)
theorem checkn1101 : CornerKernel.rawCheck fn1101 tn1101 cn1101.box = true := by decide +kernel
theorem arean1101 : StrictCut cn1101 := physical cn1101 fn1101 tn1101 checkn1101
def cn110 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
theorem splitn110 : WormCoverage.split cn110.box 4 (-6996342021120067) = some (cn1100.box,cn1101.box) := by decide +kernel
theorem arean110 : StrictCut cn110 :=
  CloudFourSplit.join cn110 cn1100 cn1101 4 (-6996342021120067) splitn110 arean1100 arean1101
def cn111 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨16135623417267968,[9, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13509229402750208,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨13151042224371968,[11, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10464231090745088,[12, 0, 9, 7, 2, 10, 3, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9799945514971904,[4, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8997522387820800,[9, 2, 8, 10, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn11 : WormCoverage.split cn11.box 7 (3399620991714097) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 7 (3399620991714097) splitn11 arean110 arean111
def cn1 : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (7479166181771014) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (7479166181771014) splitn1 arean10 arean11
def cn : Cut := ⟨23247,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16998104958570488) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16998104958570488) splitn arean0 arean1
end FifthStrict.CloudFourTree23247
