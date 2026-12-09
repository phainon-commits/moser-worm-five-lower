import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0871
def c20884 : Cut := ⟨20884,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-5381801554707744),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f20884 : AnnotatedLeaf := [⟨⟨5771055446950475,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12015307420924897,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13645444679878998,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨496736517993499,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40129049972180064,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 7 true (.side 12 true) .terminal .terminal))⟩]
def t20884 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)) .done)
def c20977 : Cut := ⟨20977,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f20977 : AnnotatedLeaf := [⟨⟨8452538230477050,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨15638025959569530,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨22247723720501485,[0, 9, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨14190597646197486,[0, 9, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨11528708481182383,[0, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t20977 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)
def c21018 : Cut := ⟨21018,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-13598483966856393),(-15512290790235305,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f21018 : AnnotatedLeaf := [⟨⟨8018474869228263,[5, 6, 1, 11, 4, 0, 9]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21387352762322188,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32138918701208100,[2, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨415184398858719,[5, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨10097663306310663,[5, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t21018 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done) .done)
def c21063 : Cut := ⟨21063,[(61310060517579817,63668139768255964),(84890853024341283,90196531338362613),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21063 : AnnotatedLeaf := [⟨⟨17517657468880980,[0, 9, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨97771778913698,[0, 9, 2, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9615684212890405,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26014413201917815,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18812067375325035,[5, 3, 4, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩]
def t21063 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done))
def c21079 : Cut := ⟨21079,[(61310060517579817,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f21079 : AnnotatedLeaf := [⟨⟨23497250967937537,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14457835123190158,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10584433198876870,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3642696350461152,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19875378397462217,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t21079 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)) .done)
def c21159 : Cut := ⟨21159,[(63668139768255964,64847179393594037),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9926512201204698,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21159 : AnnotatedLeaf := [⟨⟨7918320017699264,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3440386584749137,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31313098097328246,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11739357256079625,[5, 10, 3, 4, 0, 9, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨17646432082071662,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t21159 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done))
def c21162 : Cut := ⟨21162,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21162 : AnnotatedLeaf := [⟨⟨2040367340395249,[0, 2, 3, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37069491270814939,[0, 9, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5825667687070094,[0, 8, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18387709160411722,[0, 9, 5, 3, 11, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8734358579235930,[0, 9, 8, 5, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t21162 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)) .done)
def c21373 : Cut := ⟨21373,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f21373 : AnnotatedLeaf := [⟨⟨1292377232479428,[0, 9, 7, 2, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨41778266034124368,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13591558727666188,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2518055073613589,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12877336970044361,[0, 9, 2, 1, 11, 6, 12]⟩,(.rotate 2 .terminal)⟩]
def t21373 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)) .done)
def cuts : List Cut := [c20884,c20977,c21018,c21063,c21079,c21159,c21162,c21373]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20884,t20884,c20884.box),(f20977,t20977,c20977.box),(f21018,t21018,c21018.box),(f21063,t21063,c21063.box),(f21079,t21079,c21079.box),(f21159,t21159,c21159.box),(f21162,t21162,c21162.box),(f21373,t21373,c21373.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20884 : FifthStrict.CornerKernel.rawCheck f20884 t20884 c20884.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20884 : StrictCut c20884 := physical c20884 f20884 t20884 check20884
theorem check20977 : FifthStrict.CornerKernel.rawCheck f20977 t20977 c20977.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20977 : StrictCut c20977 := physical c20977 f20977 t20977 check20977
theorem check21018 : FifthStrict.CornerKernel.rawCheck f21018 t21018 c21018.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21018 : StrictCut c21018 := physical c21018 f21018 t21018 check21018
theorem check21063 : FifthStrict.CornerKernel.rawCheck f21063 t21063 c21063.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21063 : StrictCut c21063 := physical c21063 f21063 t21063 check21063
theorem check21079 : FifthStrict.CornerKernel.rawCheck f21079 t21079 c21079.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21079 : StrictCut c21079 := physical c21079 f21079 t21079 check21079
theorem check21159 : FifthStrict.CornerKernel.rawCheck f21159 t21159 c21159.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21159 : StrictCut c21159 := physical c21159 f21159 t21159 check21159
theorem check21162 : FifthStrict.CornerKernel.rawCheck f21162 t21162 c21162.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21162 : StrictCut c21162 := physical c21162 f21162 t21162 check21162
theorem check21373 : FifthStrict.CornerKernel.rawCheck f21373 t21373 c21373.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21373 : StrictCut c21373 := physical c21373 f21373 t21373 check21373
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20884
  · exact area20977
  · exact area21018
  · exact area21063
  · exact area21079
  · exact area21159
  · exact area21162
  · exact area21373
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0871
