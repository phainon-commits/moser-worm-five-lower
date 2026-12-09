import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0158
def c16583 : Cut := ⟨16583,[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,2690900777353871),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16583 : AnnotatedLeaf := [⟨⟨7680024041006361,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28712933827654002,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9498176209739776,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20015278648632418,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6151181310895376,[9, 2, 10, 1, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t16583 : CornerProof.Search := (.branch (2,3) .done .done)
def c16770 : Cut := ⟨16770,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f16770 : AnnotatedLeaf := [⟨⟨2583998727496585,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39991181609109181,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8893978841060470,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9319751095812888,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11268683764448809,[0, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩]
def t16770 : CornerProof.Search := (.branch (1,0) .done .done)
def c16834 : Cut := ⟨16834,[(68384298269608258,70742377520284405),(344426950551884685,344869090411386463),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8341792409797002,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-33811584850416)]⟩
def f16834 : AnnotatedLeaf := [⟨⟨12911491476984805,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3428370908885719,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5947363019452177,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22515252670462040,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27255115962143193,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16834 : CornerProof.Search := (.branch (2,3) .done .done)
def c16835 : Cut := ⟨16835,[(68384298269608258,70742377520284405),(344426950551884685,344869090411386463),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8341792409797002,-8072702332061615),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16835 : AnnotatedLeaf := [⟨⟨12911491476984805,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3428370908885719,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5947363019452177,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22515252670462040,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27255115962143193,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16835 : CornerProof.Search := (.branch (2,3) .done .done)
def c16885 : Cut := ⟨16885,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16885 : AnnotatedLeaf := [⟨⟨29611335155924743,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26327549034455225,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1045010069388279,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10373380180877075,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4700319597282612,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16885 : CornerProof.Search := (.branch (1,3) .done .done)
def c16918 : Cut := ⟨16918,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16918 : AnnotatedLeaf := [⟨⟨12783990752481462,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26757806585780355,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7366442938580978,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3424621319922361,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21724732441162777,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t16918 : CornerProof.Search := (.branch (1,3) .done .done)
def c16936 : Cut := ⟨16936,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f16936 : AnnotatedLeaf := [⟨⟨8735325961171215,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨8533492640069146,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11610329858941730,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24833259098440190,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18345186479305652,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16936 : CornerProof.Search := (.branch (1,1) .done .done)
def c16937 : Cut := ⟨16937,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16937 : AnnotatedLeaf := [⟨⟨1771286340145424,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21899154526988673,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7033332347640539,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11287847603141852,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30065973220011445,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16937 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c16583,c16770,c16834,c16835,c16885,c16918,c16936,c16937]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16583,t16583,c16583.box),(f16770,t16770,c16770.box),(f16834,t16834,c16834.box),(f16835,t16835,c16835.box),(f16885,t16885,c16885.box),(f16918,t16918,c16918.box),(f16936,t16936,c16936.box),(f16937,t16937,c16937.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16583 : FifthStrict.CornerKernel.rawCheck f16583 t16583 c16583.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16583 : StrictCut c16583 := physical c16583 f16583 t16583 check16583
theorem check16770 : FifthStrict.CornerKernel.rawCheck f16770 t16770 c16770.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16770 : StrictCut c16770 := physical c16770 f16770 t16770 check16770
theorem check16834 : FifthStrict.CornerKernel.rawCheck f16834 t16834 c16834.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16834 : StrictCut c16834 := physical c16834 f16834 t16834 check16834
theorem check16835 : FifthStrict.CornerKernel.rawCheck f16835 t16835 c16835.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16835 : StrictCut c16835 := physical c16835 f16835 t16835 check16835
theorem check16885 : FifthStrict.CornerKernel.rawCheck f16885 t16885 c16885.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16885 : StrictCut c16885 := physical c16885 f16885 t16885 check16885
theorem check16918 : FifthStrict.CornerKernel.rawCheck f16918 t16918 c16918.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16918 : StrictCut c16918 := physical c16918 f16918 t16918 check16918
theorem check16936 : FifthStrict.CornerKernel.rawCheck f16936 t16936 c16936.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16936 : StrictCut c16936 := physical c16936 f16936 t16936 check16936
theorem check16937 : FifthStrict.CornerKernel.rawCheck f16937 t16937 c16937.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16937 : StrictCut c16937 := physical c16937 f16937 t16937 check16937
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16583
  · exact area16770
  · exact area16834
  · exact area16835
  · exact area16885
  · exact area16918
  · exact area16936
  · exact area16937
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0158
