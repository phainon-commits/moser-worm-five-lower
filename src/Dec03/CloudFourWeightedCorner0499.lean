import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0499
def c28800 : Cut := ⟨28800,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28800 : AnnotatedLeaf := [⟨⟨7198149257171259,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24889226423068971,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39970218357687704,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28800 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c28801 : Cut := ⟨28801,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28801 : AnnotatedLeaf := [⟨⟨24361751576114036,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5661142978116529,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42034699483697369,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t28801 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c28839 : Cut := ⟨28839,[(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f28839 : AnnotatedLeaf := [⟨⟨4855672743609435,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5517070664309126,[2, 7, 10, 11, 4, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨61684850630009373,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28839 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c28844 : Cut := ⟨28844,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,8159090380113834),(-12916323731298583,-5045496513541746),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f28844 : AnnotatedLeaf := [⟨⟨3190104836094342,[2, 7, 10, 11, 1, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨47564135303200998,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21303353898632594,[0, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t28844 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def c28891 : Cut := ⟨28891,[(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16943895039783839,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f28891 : AnnotatedLeaf := [⟨⟨13165199852466479,[4, 9, 5, 10, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7534295915745560,[4, 9, 2, 10, 1, 7, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51358098269715895,[5, 6, 10, 1, 7, 12, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28891 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (2,1) .done .done) .done))
def c28928 : Cut := ⟨28928,[(57772941641565597,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28928 : AnnotatedLeaf := [⟨⟨50576226176680282,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨537518522642318,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20943849338605335,[0, 9, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t28928 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c29050 : Cut := ⟨29050,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29050 : AnnotatedLeaf := [⟨⟨54802161610456250,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨2114556900353420,[0, 2, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15140875527118264,[0, 2, 12, 1, 4]⟩,.terminal⟩]
def t29050 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c29074 : Cut := ⟨29074,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(2719696793371278,8159090380113834),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29074 : AnnotatedLeaf := [⟨⟨5224415303365139,[0, 9, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨40055456150366297,[0, 9, 2, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨26777722584196498,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t29074 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c28800,c28801,c28839,c28844,c28891,c28928,c29050,c29074]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28800,t28800,c28800.box),(f28801,t28801,c28801.box),(f28839,t28839,c28839.box),(f28844,t28844,c28844.box),(f28891,t28891,c28891.box),(f28928,t28928,c28928.box),(f29050,t29050,c29050.box),(f29074,t29074,c29074.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28800 : FifthStrict.CornerKernel.rawCheck f28800 t28800 c28800.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28800 : StrictCut c28800 := physical c28800 f28800 t28800 check28800
theorem check28801 : FifthStrict.CornerKernel.rawCheck f28801 t28801 c28801.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28801 : StrictCut c28801 := physical c28801 f28801 t28801 check28801
theorem check28839 : FifthStrict.CornerKernel.rawCheck f28839 t28839 c28839.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28839 : StrictCut c28839 := physical c28839 f28839 t28839 check28839
theorem check28844 : FifthStrict.CornerKernel.rawCheck f28844 t28844 c28844.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28844 : StrictCut c28844 := physical c28844 f28844 t28844 check28844
theorem check28891 : FifthStrict.CornerKernel.rawCheck f28891 t28891 c28891.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28891 : StrictCut c28891 := physical c28891 f28891 t28891 check28891
theorem check28928 : FifthStrict.CornerKernel.rawCheck f28928 t28928 c28928.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28928 : StrictCut c28928 := physical c28928 f28928 t28928 check28928
theorem check29050 : FifthStrict.CornerKernel.rawCheck f29050 t29050 c29050.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29050 : StrictCut c29050 := physical c29050 f29050 t29050 check29050
theorem check29074 : FifthStrict.CornerKernel.rawCheck f29074 t29074 c29074.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29074 : StrictCut c29074 := physical c29074 f29074 t29074 check29074
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28800
  · exact area28801
  · exact area28839
  · exact area28844
  · exact area28891
  · exact area28928
  · exact area29050
  · exact area29074
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0499
