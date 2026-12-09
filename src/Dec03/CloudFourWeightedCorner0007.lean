import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0007
def c7863 : Cut := ⟨7863,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7863 : AnnotatedLeaf := [⟨⟨11359838194905173,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨60697755843022762,[2, 7, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t7863 : CornerProof.Search := (.branch (2,1) .done .done)
def c7970 : Cut := ⟨7970,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7970 : AnnotatedLeaf := [⟨⟨26580030269110434,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45477563768817501,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t7970 : CornerProof.Search := (.branch (2,3) .done .done)
def c8003 : Cut := ⟨8003,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8003 : AnnotatedLeaf := [⟨⟨410202986155652,[6, 2, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨71647391051772283,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t8003 : CornerProof.Search := (.branch (1,3) .done .done)
def c8167 : Cut := ⟨8167,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8167 : AnnotatedLeaf := [⟨⟨62271019701957527,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9786574335970408,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8167 : CornerProof.Search := (.branch (2,3) .done .done)
def c8173 : Cut := ⟨8173,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8173 : AnnotatedLeaf := [⟨⟨31531452855447092,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40526141182480843,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t8173 : CornerProof.Search := (.branch (1,0) .done .done)
def c8436 : Cut := ⟨8436,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8436 : AnnotatedLeaf := [⟨⟨44527883734613579,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27529710303314356,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8436 : CornerProof.Search := (.branch (2,3) .done .done)
def c8441 : Cut := ⟨8441,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8441 : AnnotatedLeaf := [⟨⟨46780796910184308,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25276797127743627,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8441 : CornerProof.Search := (.branch (2,3) .done .done)
def c8692 : Cut := ⟨8692,[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8692 : AnnotatedLeaf := [⟨⟨19876554521512104,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52181039516415831,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8692 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c7863,c7970,c8003,c8167,c8173,c8436,c8441,c8692]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7863,t7863,c7863.box),(f7970,t7970,c7970.box),(f8003,t8003,c8003.box),(f8167,t8167,c8167.box),(f8173,t8173,c8173.box),(f8436,t8436,c8436.box),(f8441,t8441,c8441.box),(f8692,t8692,c8692.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7863 : FifthStrict.CornerKernel.rawCheck f7863 t7863 c7863.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7863 : StrictCut c7863 := physical c7863 f7863 t7863 check7863
theorem check7970 : FifthStrict.CornerKernel.rawCheck f7970 t7970 c7970.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7970 : StrictCut c7970 := physical c7970 f7970 t7970 check7970
theorem check8003 : FifthStrict.CornerKernel.rawCheck f8003 t8003 c8003.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8003 : StrictCut c8003 := physical c8003 f8003 t8003 check8003
theorem check8167 : FifthStrict.CornerKernel.rawCheck f8167 t8167 c8167.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8167 : StrictCut c8167 := physical c8167 f8167 t8167 check8167
theorem check8173 : FifthStrict.CornerKernel.rawCheck f8173 t8173 c8173.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8173 : StrictCut c8173 := physical c8173 f8173 t8173 check8173
theorem check8436 : FifthStrict.CornerKernel.rawCheck f8436 t8436 c8436.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8436 : StrictCut c8436 := physical c8436 f8436 t8436 check8436
theorem check8441 : FifthStrict.CornerKernel.rawCheck f8441 t8441 c8441.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8441 : StrictCut c8441 := physical c8441 f8441 t8441 check8441
theorem check8692 : FifthStrict.CornerKernel.rawCheck f8692 t8692 c8692.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8692 : StrictCut c8692 := physical c8692 f8692 t8692 check8692
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7863
  · exact area7970
  · exact area8003
  · exact area8167
  · exact area8173
  · exact area8436
  · exact area8441
  · exact area8692
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0007
