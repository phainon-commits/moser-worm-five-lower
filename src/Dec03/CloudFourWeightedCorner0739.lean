import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0739
def c16450 : Cut := ⟨16450,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16450 : AnnotatedLeaf := [⟨⟨2000093702569105,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1512658522432472,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1866599803854439,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨58989639799725717,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7688602209346200,[9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16450 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)
def c16632 : Cut := ⟨16632,[(56593902016227524,61310060517579817),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16632 : AnnotatedLeaf := [⟨⟨3482216237743153,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2005358880913221,[0, 6, 2, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26839218147054753,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨27141733797411812,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12589066974804995,[0, 9, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t16632 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c16691 : Cut := ⟨16691,[(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f16691 : AnnotatedLeaf := [⟨⟨10914119461800106,[0, 6, 2, 7, 1, 9, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3779696355528921,[0, 6, 2, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18830572899583412,[0, 2, 7, 1, 3, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23029660088910980,[0, 6, 2, 12, 1, 3, 4, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15503545232104515,[4, 0, 2, 1, 9, 8]⟩,(.rotate 2 .terminal)⟩]
def t16691 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done .done)) .done) .done)
def c16695 : Cut := ⟨16695,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16695 : AnnotatedLeaf := [⟨⟨23567453295101770,[4, 0, 6, 2, 1, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5917001696319484,[0, 6, 2, 7, 12, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨23236955807784855,[4, 0, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨8692467320481229,[2, 1, 3, 4, 10, 0, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10643715918240596,[2, 12, 1, 8, 4, 10, 0, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t16695 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)
def c16715 : Cut := ⟨16715,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(1768559438007110,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f16715 : AnnotatedLeaf := [⟨⟨13334899881939036,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14765710633262024,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27669285646793040,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14153032437158445,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2134665438775389,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16715 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done)
def c16756 : Cut := ⟨16756,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16756 : AnnotatedLeaf := [⟨⟨543158614642854,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨33398678983908909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨520573026482794,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15578961142370175,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22016222270523201,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t16756 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)
def c16771 : Cut := ⟨16771,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f16771 : AnnotatedLeaf := [⟨⟨2583998727496585,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39991181609109181,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8893978841060470,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9319751095812888,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11268683764448809,[0, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩]
def t16771 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)
def c16856 : Cut := ⟨16856,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f16856 : AnnotatedLeaf := [⟨⟨21189992552594149,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4969335532723070,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13664498392377233,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13889354619200601,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18344412941032881,[0, 9, 6, 2, 7, 1, 11, 3, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16856 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c16450,c16632,c16691,c16695,c16715,c16756,c16771,c16856]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16450,t16450,c16450.box),(f16632,t16632,c16632.box),(f16691,t16691,c16691.box),(f16695,t16695,c16695.box),(f16715,t16715,c16715.box),(f16756,t16756,c16756.box),(f16771,t16771,c16771.box),(f16856,t16856,c16856.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16450 : FifthStrict.CornerKernel.rawCheck f16450 t16450 c16450.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16450 : StrictCut c16450 := physical c16450 f16450 t16450 check16450
theorem check16632 : FifthStrict.CornerKernel.rawCheck f16632 t16632 c16632.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16632 : StrictCut c16632 := physical c16632 f16632 t16632 check16632
theorem check16691 : FifthStrict.CornerKernel.rawCheck f16691 t16691 c16691.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16691 : StrictCut c16691 := physical c16691 f16691 t16691 check16691
theorem check16695 : FifthStrict.CornerKernel.rawCheck f16695 t16695 c16695.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16695 : StrictCut c16695 := physical c16695 f16695 t16695 check16695
theorem check16715 : FifthStrict.CornerKernel.rawCheck f16715 t16715 c16715.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16715 : StrictCut c16715 := physical c16715 f16715 t16715 check16715
theorem check16756 : FifthStrict.CornerKernel.rawCheck f16756 t16756 c16756.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16756 : StrictCut c16756 := physical c16756 f16756 t16756 check16756
theorem check16771 : FifthStrict.CornerKernel.rawCheck f16771 t16771 c16771.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16771 : StrictCut c16771 := physical c16771 f16771 t16771 check16771
theorem check16856 : FifthStrict.CornerKernel.rawCheck f16856 t16856 c16856.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16856 : StrictCut c16856 := physical c16856 f16856 t16856 check16856
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16450
  · exact area16632
  · exact area16691
  · exact area16695
  · exact area16715
  · exact area16756
  · exact area16771
  · exact area16856
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0739
