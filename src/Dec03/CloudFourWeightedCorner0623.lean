import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0623
def c26670 : Cut := ⟨26670,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f26670 : AnnotatedLeaf := [⟨⟨17826391599725745,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18008218345814133,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6575899650851623,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17204830936062705,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4490378283843634,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7951875221630094,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26670 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c26727 : Cut := ⟨26727,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]⟩
def f26727 : AnnotatedLeaf := [⟨⟨2548715433212823,[2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21364505122102813,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨11081711291162184,[4, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10002534970524809,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14311070291012863,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12749056929912441,[0, 2, 1, 11, 3, 5]⟩,.terminal⟩]
def t26727 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c26776 : Cut := ⟨26776,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-2719696793371279,-2039772595028460),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26776 : AnnotatedLeaf := [⟨⟨14575062308281137,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10010912540525382,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11063029146010464,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12854751309826707,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996574492766859,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15557264240517385,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t26776 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c26797 : Cut := ⟨26797,[(56593902016227524,66026219018932111),(333373454064340247,334257733783343802),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26797 : AnnotatedLeaf := [⟨⟨4160596328435516,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5968894621184244,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24621710443475343,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20124904478128337,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8615325198492796,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8566162968211697,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t26797 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) .done .done)))
def c26907 : Cut := ⟨26907,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(339962099171409,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f26907 : AnnotatedLeaf := [⟨⟨267572616862542,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨19141183355636987,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨105978418200906,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31929556290699866,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10854794804916650,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9758508551610982,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26907 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c26917 : Cut := ⟨26917,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26917 : AnnotatedLeaf := [⟨⟨2239206452090427,[2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27319056988788689,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11179482288426287,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3309345742708305,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18033949320011542,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9976553245902683,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26917 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
def c26925 : Cut := ⟨26925,[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26925 : AnnotatedLeaf := [⟨⟨5284887189203273,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17747942641211841,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨456278341165760,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4925377296914055,[0, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24035002092493409,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19608106476939595,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26925 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c27086 : Cut := ⟨27086,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27086 : AnnotatedLeaf := [⟨⟨8030139776730715,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7732558991301440,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15851324852808974,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1215415685606239,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20593481516793415,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18634673214687150,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t27086 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c26670,c26727,c26776,c26797,c26907,c26917,c26925,c27086]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26670,t26670,c26670.box),(f26727,t26727,c26727.box),(f26776,t26776,c26776.box),(f26797,t26797,c26797.box),(f26907,t26907,c26907.box),(f26917,t26917,c26917.box),(f26925,t26925,c26925.box),(f27086,t27086,c27086.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26670 : FifthStrict.CornerKernel.rawCheck f26670 t26670 c26670.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26670 : StrictCut c26670 := physical c26670 f26670 t26670 check26670
theorem check26727 : FifthStrict.CornerKernel.rawCheck f26727 t26727 c26727.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26727 : StrictCut c26727 := physical c26727 f26727 t26727 check26727
theorem check26776 : FifthStrict.CornerKernel.rawCheck f26776 t26776 c26776.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26776 : StrictCut c26776 := physical c26776 f26776 t26776 check26776
theorem check26797 : FifthStrict.CornerKernel.rawCheck f26797 t26797 c26797.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26797 : StrictCut c26797 := physical c26797 f26797 t26797 check26797
theorem check26907 : FifthStrict.CornerKernel.rawCheck f26907 t26907 c26907.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26907 : StrictCut c26907 := physical c26907 f26907 t26907 check26907
theorem check26917 : FifthStrict.CornerKernel.rawCheck f26917 t26917 c26917.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26917 : StrictCut c26917 := physical c26917 f26917 t26917 check26917
theorem check26925 : FifthStrict.CornerKernel.rawCheck f26925 t26925 c26925.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26925 : StrictCut c26925 := physical c26925 f26925 t26925 check26925
theorem check27086 : FifthStrict.CornerKernel.rawCheck f27086 t27086 c27086.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27086 : StrictCut c27086 := physical c27086 f27086 t27086 check27086
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26670
  · exact area26727
  · exact area26776
  · exact area26797
  · exact area26907
  · exact area26917
  · exact area26925
  · exact area27086
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0623
