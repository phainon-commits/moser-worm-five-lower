import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0266
def c10087 : Cut := ⟨10087,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10087 : AnnotatedLeaf := [⟨⟨32125976501020785,[9, 2, 1, 11, 4, 7, 12]⟩,.terminal⟩,⟨⟨31784956082958541,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8146661453948608,[9, 8, 1, 6, 4, 7, 12]⟩,.terminal⟩]
def t10087 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c10106 : Cut := ⟨10106,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10106 : AnnotatedLeaf := [⟨⟨39640830917606943,[4, 12, 0, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨10763489546647281,[0, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21653273573673711,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t10106 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c10236 : Cut := ⟨10236,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10236 : AnnotatedLeaf := [⟨⟨23692011475694980,[0, 6, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31417677733513688,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16947904828719266,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10236 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def c10376 : Cut := ⟨10376,[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10376 : AnnotatedLeaf := [⟨⟨8217569224958473,[0, 5, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38045938467418536,[0, 5, 6, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25794086345550926,[0, 5, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t10376 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c10381 : Cut := ⟨10381,[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10381 : AnnotatedLeaf := [⟨⟨26672444709924829,[2, 1, 8, 0, 5]⟩,.terminal⟩,⟨⟨4974456156558852,[0, 5, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40410693171444254,[0, 5, 6, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t10381 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c10628 : Cut := ⟨10628,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10628 : AnnotatedLeaf := [⟨⟨23402707753025187,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25391829680084823,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23263056604817924,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t10628 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c10638 : Cut := ⟨10638,[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(93533639364991,4305441243766194)]⟩
def f10638 : AnnotatedLeaf := [⟨⟨8261640866189528,[0, 9, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17990898492462684,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45805054679275723,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t10638 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c10648 : Cut := ⟨10648,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10648 : AnnotatedLeaf := [⟨⟨16828708741928795,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33659039788529760,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21569845507469380,[4, 7, 0, 8, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t10648 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def cuts : List Cut := [c10087,c10106,c10236,c10376,c10381,c10628,c10638,c10648]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10087,t10087,c10087.box),(f10106,t10106,c10106.box),(f10236,t10236,c10236.box),(f10376,t10376,c10376.box),(f10381,t10381,c10381.box),(f10628,t10628,c10628.box),(f10638,t10638,c10638.box),(f10648,t10648,c10648.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10087 : FifthStrict.CornerKernel.rawCheck f10087 t10087 c10087.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10087 : StrictCut c10087 := physical c10087 f10087 t10087 check10087
theorem check10106 : FifthStrict.CornerKernel.rawCheck f10106 t10106 c10106.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10106 : StrictCut c10106 := physical c10106 f10106 t10106 check10106
theorem check10236 : FifthStrict.CornerKernel.rawCheck f10236 t10236 c10236.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10236 : StrictCut c10236 := physical c10236 f10236 t10236 check10236
theorem check10376 : FifthStrict.CornerKernel.rawCheck f10376 t10376 c10376.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10376 : StrictCut c10376 := physical c10376 f10376 t10376 check10376
theorem check10381 : FifthStrict.CornerKernel.rawCheck f10381 t10381 c10381.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10381 : StrictCut c10381 := physical c10381 f10381 t10381 check10381
theorem check10628 : FifthStrict.CornerKernel.rawCheck f10628 t10628 c10628.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10628 : StrictCut c10628 := physical c10628 f10628 t10628 check10628
theorem check10638 : FifthStrict.CornerKernel.rawCheck f10638 t10638 c10638.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10638 : StrictCut c10638 := physical c10638 f10638 t10638 check10638
theorem check10648 : FifthStrict.CornerKernel.rawCheck f10648 t10648 c10648.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10648 : StrictCut c10648 := physical c10648 f10648 t10648 check10648
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10087
  · exact area10106
  · exact area10236
  · exact area10376
  · exact area10381
  · exact area10628
  · exact area10638
  · exact area10648
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0266
