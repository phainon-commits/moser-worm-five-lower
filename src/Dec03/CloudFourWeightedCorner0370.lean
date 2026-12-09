import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0370
def c5867 : Cut := ⟨5867,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5867 : AnnotatedLeaf := [⟨⟨11243089893341080,[2, 1, 8, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨11371542642648399,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44635588175786482,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4508786184365371,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨298587141786601,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5867 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c5868 : Cut := ⟨5868,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5868 : AnnotatedLeaf := [⟨⟨11243089893341080,[2, 1, 8, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨11371542642648399,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44635588175786482,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4508786184365371,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨298587141786601,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t5868 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c5941 : Cut := ⟨5941,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5941 : AnnotatedLeaf := [⟨⟨19273478360102050,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6038930927651814,[2, 1, 12, 9, 6]⟩,.terminal⟩,⟨⟨20133110324879782,[9, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26045939237986124,[2, 10, 1, 4, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨566135187308164,[2, 7, 1, 4, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t5941 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c5953 : Cut := ⟨5953,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5953 : AnnotatedLeaf := [⟨⟨19273478360102050,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6038930927651814,[2, 1, 12, 9, 6]⟩,.terminal⟩,⟨⟨20133110324879782,[9, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26045939237986124,[2, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨566135187308164,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t5953 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c6166 : Cut := ⟨6166,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6166 : AnnotatedLeaf := [⟨⟨13344569146367798,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7790409789889003,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9094284604130717,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29903239460566072,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11925091036974343,[0, 9, 6, 2, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩]
def t6166 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c6305 : Cut := ⟨6305,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6305 : AnnotatedLeaf := [⟨⟨13674374880781949,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨194977689345873,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15431487061605835,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24885579227946742,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17871175178247535,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6305 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c6412 : Cut := ⟨6412,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8939041417692396),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6412 : AnnotatedLeaf := [⟨⟨3715663239278245,[6, 2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5240447109232261,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16224592573263991,[6, 2, 7, 1, 11, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2860528172771637,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44016362943381800,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t6412 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c6580 : Cut := ⟨6580,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11967203440485148),(-16318180760227671,-10878787173485114),(4391795064461247,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6580 : AnnotatedLeaf := [⟨⟨7024783146462052,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16226001066828,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9394757195826746,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4898488568454749,[9, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨50723339126117559,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6580 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c5867,c5868,c5941,c5953,c6166,c6305,c6412,c6580]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5867,t5867,c5867.box),(f5868,t5868,c5868.box),(f5941,t5941,c5941.box),(f5953,t5953,c5953.box),(f6166,t6166,c6166.box),(f6305,t6305,c6305.box),(f6412,t6412,c6412.box),(f6580,t6580,c6580.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5867 : FifthStrict.CornerKernel.rawCheck f5867 t5867 c5867.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5867 : StrictCut c5867 := physical c5867 f5867 t5867 check5867
theorem check5868 : FifthStrict.CornerKernel.rawCheck f5868 t5868 c5868.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5868 : StrictCut c5868 := physical c5868 f5868 t5868 check5868
theorem check5941 : FifthStrict.CornerKernel.rawCheck f5941 t5941 c5941.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5941 : StrictCut c5941 := physical c5941 f5941 t5941 check5941
theorem check5953 : FifthStrict.CornerKernel.rawCheck f5953 t5953 c5953.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5953 : StrictCut c5953 := physical c5953 f5953 t5953 check5953
theorem check6166 : FifthStrict.CornerKernel.rawCheck f6166 t6166 c6166.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6166 : StrictCut c6166 := physical c6166 f6166 t6166 check6166
theorem check6305 : FifthStrict.CornerKernel.rawCheck f6305 t6305 c6305.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6305 : StrictCut c6305 := physical c6305 f6305 t6305 check6305
theorem check6412 : FifthStrict.CornerKernel.rawCheck f6412 t6412 c6412.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6412 : StrictCut c6412 := physical c6412 f6412 t6412 check6412
theorem check6580 : FifthStrict.CornerKernel.rawCheck f6580 t6580 c6580.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6580 : StrictCut c6580 := physical c6580 f6580 t6580 check6580
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5867
  · exact area5868
  · exact area5941
  · exact area5953
  · exact area6166
  · exact area6305
  · exact area6412
  · exact area6580
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0370
