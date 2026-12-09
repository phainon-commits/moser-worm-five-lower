import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0233
def c27315 : Cut := ⟨27315,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195)]⟩
def f27315 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27315 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done (.branch (2,0) (.branch (0,1) (.branch (1,2) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done) .done))) .done)
def c8811 : Cut := ⟨8811,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8811 : AnnotatedLeaf := [⟨⟨13233212961018368,[1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨58824381076909568,[2, 1, 11, 4, 0, 6]⟩,.terminal⟩]
def t8811 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))))) .done) .done) .done)
def c26002 : Cut := ⟨26002,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-784253236230596)]⟩
def f26002 : AnnotatedLeaf := [⟨⟨33409405676185856,[1, 11, 5, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨38648188361742080,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t26002 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))) .done)) .done) .done)
def c34372 : Cut := ⟨34372,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f34372 : AnnotatedLeaf := [⟨⟨55334983043840256,[7, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨16722610994087680,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩]
def t34372 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (0,0) (.branch (2,3) (.branch (1,0) .done (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)) .done) .done)) .done)
def c35080 : Cut := ⟨35080,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195)]⟩
def f35080 : AnnotatedLeaf := [⟨⟨17892933466611968,[9, 2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨54164660571315968,[0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t35080 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) (.branch (0,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done .done))) .done) .done))))
def c4713 : Cut := ⟨4713,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16246271604833461),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(746511630201350,2152720621883097)]⟩
def f4713 : AnnotatedLeaf := [⟨⟨30264523255132160,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨38770269756248576,[11, 6, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3022801026547200,[1, 6, 4, 12, 0, 2, 10]⟩,.terminal⟩]
def t4713 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,3) (.branch (2,1) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))) .done) .done) .done))
def c2201 : Cut := ⟨2201,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f2201 : AnnotatedLeaf := [⟨⟨27121725914194688,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18614023213244928,[7, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17895480216024064,[7, 1, 3, 4, 0, 6, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨8426364694464256,[7, 1, 11, 8, 5, 4, 0, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩]
def t2201 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done))) .done) .done)
def c12551 : Cut := ⟨12551,[(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-11558711371827934),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f12551 : AnnotatedLeaf := [⟨⟨43827011077093120,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨11901941149414400,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨5803928787570432,[7, 0, 2, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨10524713023849984,[10, 1, 6, 4, 7, 12, 9, 0, 2]⟩,.terminal⟩]
def t12551 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done) .done))))
def cuts : List Cut := [c27315,c8811,c26002,c34372,c35080,c4713,c2201,c12551]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27315,t27315,c27315.box),(f8811,t8811,c8811.box),(f26002,t26002,c26002.box),(f34372,t34372,c34372.box),(f35080,t35080,c35080.box),(f4713,t4713,c4713.box),(f2201,t2201,c2201.box),(f12551,t12551,c12551.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27315 : FifthStrict.CornerKernel.rawCheck f27315 t27315 c27315.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27315 : StrictCut c27315 := physical c27315 f27315 t27315 check27315
theorem check8811 : FifthStrict.CornerKernel.rawCheck f8811 t8811 c8811.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8811 : StrictCut c8811 := physical c8811 f8811 t8811 check8811
theorem check26002 : FifthStrict.CornerKernel.rawCheck f26002 t26002 c26002.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26002 : StrictCut c26002 := physical c26002 f26002 t26002 check26002
theorem check34372 : FifthStrict.CornerKernel.rawCheck f34372 t34372 c34372.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34372 : StrictCut c34372 := physical c34372 f34372 t34372 check34372
theorem check35080 : FifthStrict.CornerKernel.rawCheck f35080 t35080 c35080.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35080 : StrictCut c35080 := physical c35080 f35080 t35080 check35080
theorem check4713 : FifthStrict.CornerKernel.rawCheck f4713 t4713 c4713.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4713 : StrictCut c4713 := physical c4713 f4713 t4713 check4713
theorem check2201 : FifthStrict.CornerKernel.rawCheck f2201 t2201 c2201.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2201 : StrictCut c2201 := physical c2201 f2201 t2201 check2201
theorem check12551 : FifthStrict.CornerKernel.rawCheck f12551 t12551 c12551.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12551 : StrictCut c12551 := physical c12551 f12551 t12551 check12551
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27315
  · exact area8811
  · exact area26002
  · exact area34372
  · exact area35080
  · exact area4713
  · exact area2201
  · exact area12551
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0233
