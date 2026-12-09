import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0006
def c1307 : Cut := ⟨1307,[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-8159090380113836,-6799241983428197),(-5634769826641055,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-3289777206010613),(-2719696793371279,0),(2152720621883097,3434756364638985)]⟩
def f1307 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1307 : CornerProof.Search := (.branch (2,3) .done .done)
def c1311 : Cut := ⟨1311,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-3199386718897555),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f1311 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t1311 : CornerProof.Search := (.branch (2,3) .done .done)
def c1326 : Cut := ⟨1326,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8374703635009915,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1408960150622114),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f1326 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1326 : CornerProof.Search := (.branch (0,1) .done .done)
def c1331 : Cut := ⟨1331,[(56593902016227524,75458536021636699),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-10065671988538566,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f1331 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 5, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t1331 : CornerProof.Search := (.branch (1,0) .done .done)
def c1354 : Cut := ⟨1354,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12793436710426301,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f1354 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t1354 : CornerProof.Search := (.branch (0,0) .done .done)
def c1359 : Cut := ⟨1359,[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-10878787173485114,-5439393586742557),(-13272338686161774,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f1359 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t1359 : CornerProof.Search := (.branch (1,3) .done .done)
def c1431 : Cut := ⟨1431,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7649772533646983,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f1431 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t1431 : CornerProof.Search := (.branch (1,3) .done .done)
def c1432 : Cut := ⟨1432,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7804281309086870,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f1432 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t1432 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c1307,c1311,c1326,c1331,c1354,c1359,c1431,c1432]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1307,t1307,c1307.box),(f1311,t1311,c1311.box),(f1326,t1326,c1326.box),(f1331,t1331,c1331.box),(f1354,t1354,c1354.box),(f1359,t1359,c1359.box),(f1431,t1431,c1431.box),(f1432,t1432,c1432.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1307 : FifthStrict.CornerKernel.rawCheck f1307 t1307 c1307.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1307 : StrictCut c1307 := physical c1307 f1307 t1307 check1307
theorem check1311 : FifthStrict.CornerKernel.rawCheck f1311 t1311 c1311.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1311 : StrictCut c1311 := physical c1311 f1311 t1311 check1311
theorem check1326 : FifthStrict.CornerKernel.rawCheck f1326 t1326 c1326.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1326 : StrictCut c1326 := physical c1326 f1326 t1326 check1326
theorem check1331 : FifthStrict.CornerKernel.rawCheck f1331 t1331 c1331.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1331 : StrictCut c1331 := physical c1331 f1331 t1331 check1331
theorem check1354 : FifthStrict.CornerKernel.rawCheck f1354 t1354 c1354.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1354 : StrictCut c1354 := physical c1354 f1354 t1354 check1354
theorem check1359 : FifthStrict.CornerKernel.rawCheck f1359 t1359 c1359.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1359 : StrictCut c1359 := physical c1359 f1359 t1359 check1359
theorem check1431 : FifthStrict.CornerKernel.rawCheck f1431 t1431 c1431.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1431 : StrictCut c1431 := physical c1431 f1431 t1431 check1431
theorem check1432 : FifthStrict.CornerKernel.rawCheck f1432 t1432 c1432.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1432 : StrictCut c1432 := physical c1432 f1432 t1432 check1432
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1307
  · exact area1311
  · exact area1326
  · exact area1331
  · exact area1354
  · exact area1359
  · exact area1431
  · exact area1432
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0006
