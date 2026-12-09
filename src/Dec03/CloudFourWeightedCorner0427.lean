import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0427
def c30095 : Cut := ⟨30095,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f30095 : AnnotatedLeaf := [⟨⟨23864190886727385,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6569694417710741,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9637297744128507,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14012558909782637,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8113481966426574,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9860370113152089,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30095 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c30121 : Cut := ⟨30121,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-1359848396685640),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f30121 : AnnotatedLeaf := [⟨⟨15898353921825853,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1531254139026718,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4282300960529531,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34135655122711688,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4658506597733542,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11551523296100601,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30121 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c30175 : Cut := ⟨30175,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,14148475504056880),(0,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f30175 : AnnotatedLeaf := [⟨⟨22531669047708543,[9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1088215298370262,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21069969944010069,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6050044586553066,[9, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19224339188251043,[0, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2093355973034950,[0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30175 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c30780 : Cut := ⟨30780,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,2152720621883097)]⟩
def f30780 : AnnotatedLeaf := [⟨⟨17226448701450,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨810283536863355,[0, 2, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨382563998543148,[0, 2, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40678139286551121,[0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨1008418069205896,[0, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29160962698062962,[4, 0, 2, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t30780 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c30957 : Cut := ⟨30957,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30957 : AnnotatedLeaf := [⟨⟨8814347840879989,[9, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨12058883542358701,[9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20319955305932159,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11904507497007033,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2944456102505809,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16015443749244242,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30957 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
def c31034 : Cut := ⟨31034,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f31034 : AnnotatedLeaf := [⟨⟨23130213386044578,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2186455899927883,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨9552059446961517,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8525708330235038,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7516894014302295,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21146262960456622,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31034 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c31035 : Cut := ⟨31035,[(61310060517579817,66026219018932111),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f31035 : AnnotatedLeaf := [⟨⟨23130213386044578,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨2186455899927883,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9552059446961517,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8525708330235038,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7516894014302295,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21146262960456622,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31035 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c31115 : Cut := ⟨31115,[(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f31115 : AnnotatedLeaf := [⟨⟨8304275767576342,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9344128819074514,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19530111913613694,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9515361513572258,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18730947078872889,[5, 9, 7, 1, 8]⟩,.terminal⟩,⟨⟨6632768945218236,[5, 0, 2, 7, 1]⟩,.terminal⟩]
def t31115 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c30095,c30121,c30175,c30780,c30957,c31034,c31035,c31115]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30095,t30095,c30095.box),(f30121,t30121,c30121.box),(f30175,t30175,c30175.box),(f30780,t30780,c30780.box),(f30957,t30957,c30957.box),(f31034,t31034,c31034.box),(f31035,t31035,c31035.box),(f31115,t31115,c31115.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30095 : FifthStrict.CornerKernel.rawCheck f30095 t30095 c30095.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30095 : StrictCut c30095 := physical c30095 f30095 t30095 check30095
theorem check30121 : FifthStrict.CornerKernel.rawCheck f30121 t30121 c30121.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30121 : StrictCut c30121 := physical c30121 f30121 t30121 check30121
theorem check30175 : FifthStrict.CornerKernel.rawCheck f30175 t30175 c30175.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30175 : StrictCut c30175 := physical c30175 f30175 t30175 check30175
theorem check30780 : FifthStrict.CornerKernel.rawCheck f30780 t30780 c30780.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30780 : StrictCut c30780 := physical c30780 f30780 t30780 check30780
theorem check30957 : FifthStrict.CornerKernel.rawCheck f30957 t30957 c30957.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30957 : StrictCut c30957 := physical c30957 f30957 t30957 check30957
theorem check31034 : FifthStrict.CornerKernel.rawCheck f31034 t31034 c31034.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31034 : StrictCut c31034 := physical c31034 f31034 t31034 check31034
theorem check31035 : FifthStrict.CornerKernel.rawCheck f31035 t31035 c31035.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31035 : StrictCut c31035 := physical c31035 f31035 t31035 check31035
theorem check31115 : FifthStrict.CornerKernel.rawCheck f31115 t31115 c31115.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31115 : StrictCut c31115 := physical c31115 f31115 t31115 check31115
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30095
  · exact area30121
  · exact area30175
  · exact area30780
  · exact area30957
  · exact area31034
  · exact area31035
  · exact area31115
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0427
