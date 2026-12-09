import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0987
def c34136 : Cut := ⟨34136,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(208690013684838987,212227132560853208),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4480284672243584)]⟩
def f34136 : AnnotatedLeaf := [⟨⟨15603303999076038,[0, 2, 7, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14317338955717263,[0, 6, 2, 9, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42136951083134634,[0, 6, 2, 7, 1, 4, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34136 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))))) .done)
def c34999 : Cut := ⟨34999,[(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f34999 : AnnotatedLeaf := [⟨⟨17199652300894387,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8767573311034931,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46090368425998616,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t34999 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,1) .done .done) .done)) .done))) .done)
def c35180 : Cut := ⟨35180,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11218749272656522),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35180 : AnnotatedLeaf := [⟨⟨13706965737931769,[0, 2, 7, 10, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22775387430410394,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35575240869585772,[0, 9, 2, 7, 10, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t35180 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done))) .done))
def c2678 : Cut := ⟨2678,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,0),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2678 : AnnotatedLeaf := [⟨⟨24781815788128967,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6170391649293105,[0, 6, 2, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13804373770012992,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27301012830492869,[0, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2678 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done))))
def c2937 : Cut := ⟨2937,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2937 : AnnotatedLeaf := [⟨⟨20195051949268455,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1365353559475986,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21636039249041244,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28861149280142249,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t2937 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done))) .done))
def c3501 : Cut := ⟨3501,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3501 : AnnotatedLeaf := [⟨⟨6085402311198755,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8578913055073551,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24640619725245182,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32752658946410447,[0, 6, 2, 7, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 1 8 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3501 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) (.branch (1,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done) .done) .done))
def c4715 : Cut := ⟨4715,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f4715 : AnnotatedLeaf := [⟨⟨16344062711428651,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37362070143956128,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2412499131499026,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15938962051044129,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4715 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)) .done)) .done)
def c4967 : Cut := ⟨4967,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4967 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4967 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done) .done))
def cuts : List Cut := [c34136,c34999,c35180,c2678,c2937,c3501,c4715,c4967]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34136,t34136,c34136.box),(f34999,t34999,c34999.box),(f35180,t35180,c35180.box),(f2678,t2678,c2678.box),(f2937,t2937,c2937.box),(f3501,t3501,c3501.box),(f4715,t4715,c4715.box),(f4967,t4967,c4967.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34136 : FifthStrict.CornerKernel.rawCheck f34136 t34136 c34136.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34136 : StrictCut c34136 := physical c34136 f34136 t34136 check34136
theorem check34999 : FifthStrict.CornerKernel.rawCheck f34999 t34999 c34999.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34999 : StrictCut c34999 := physical c34999 f34999 t34999 check34999
theorem check35180 : FifthStrict.CornerKernel.rawCheck f35180 t35180 c35180.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35180 : StrictCut c35180 := physical c35180 f35180 t35180 check35180
theorem check2678 : FifthStrict.CornerKernel.rawCheck f2678 t2678 c2678.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2678 : StrictCut c2678 := physical c2678 f2678 t2678 check2678
theorem check2937 : FifthStrict.CornerKernel.rawCheck f2937 t2937 c2937.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2937 : StrictCut c2937 := physical c2937 f2937 t2937 check2937
theorem check3501 : FifthStrict.CornerKernel.rawCheck f3501 t3501 c3501.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3501 : StrictCut c3501 := physical c3501 f3501 t3501 check3501
theorem check4715 : FifthStrict.CornerKernel.rawCheck f4715 t4715 c4715.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4715 : StrictCut c4715 := physical c4715 f4715 t4715 check4715
theorem check4967 : FifthStrict.CornerKernel.rawCheck f4967 t4967 c4967.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4967 : StrictCut c4967 := physical c4967 f4967 t4967 check4967
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34136
  · exact area34999
  · exact area35180
  · exact area2678
  · exact area2937
  · exact area3501
  · exact area4715
  · exact area4967
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0987
