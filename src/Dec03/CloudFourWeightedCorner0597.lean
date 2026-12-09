import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0597
def c31002 : Cut := ⟨31002,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31002 : AnnotatedLeaf := [⟨⟨6247605402777617,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11238442417179948,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8659935415103267,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16909419172883404,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨29002191629983698,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t31002 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
def c31023 : Cut := ⟨31023,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31023 : AnnotatedLeaf := [⟨⟨37906902296765345,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨123467661088507,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨10396801287236806,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1534693520051182,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22095729272786093,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31023 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def c31061 : Cut := ⟨31061,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f31061 : AnnotatedLeaf := [⟨⟨14479255612112218,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26600679165315537,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨273809489856901,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24422265831817464,[0, 9, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6281583938825814,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31061 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c31079 : Cut := ⟨31079,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f31079 : AnnotatedLeaf := [⟨⟨6387828105433532,[0, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6519330476364177,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33153672499656037,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨19876169517787160,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6120593438687028,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t31079 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c31166 : Cut := ⟨31166,[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-4079545190056918,0),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31166 : AnnotatedLeaf := [⟨⟨3259953072241473,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8450152763826425,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15752562946444697,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3314002536780600,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41280922718634739,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31166 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)
def c31195 : Cut := ⟨31195,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]⟩
def f31195 : AnnotatedLeaf := [⟨⟨9338439088730125,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1546901085299731,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33727504048195709,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3399157538682801,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24045592277019568,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31195 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c31214 : Cut := ⟨31214,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-563534340508959),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f31214 : AnnotatedLeaf := [⟨⟨30034985674394942,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18890593776940462,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13066740572145837,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6227440799414437,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3837833215032255,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31214 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c31345 : Cut := ⟨31345,[(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(2719696793371278,8159090380113834),(-8438568280605730,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31345 : AnnotatedLeaf := [⟨⟨33911660742859808,[0, 6, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨962845244865027,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨5787347098272753,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨23365647428144863,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨8030093523785482,[0, 9, 6, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t31345 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def cuts : List Cut := [c31002,c31023,c31061,c31079,c31166,c31195,c31214,c31345]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31002,t31002,c31002.box),(f31023,t31023,c31023.box),(f31061,t31061,c31061.box),(f31079,t31079,c31079.box),(f31166,t31166,c31166.box),(f31195,t31195,c31195.box),(f31214,t31214,c31214.box),(f31345,t31345,c31345.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31002 : FifthStrict.CornerKernel.rawCheck f31002 t31002 c31002.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31002 : StrictCut c31002 := physical c31002 f31002 t31002 check31002
theorem check31023 : FifthStrict.CornerKernel.rawCheck f31023 t31023 c31023.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31023 : StrictCut c31023 := physical c31023 f31023 t31023 check31023
theorem check31061 : FifthStrict.CornerKernel.rawCheck f31061 t31061 c31061.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31061 : StrictCut c31061 := physical c31061 f31061 t31061 check31061
theorem check31079 : FifthStrict.CornerKernel.rawCheck f31079 t31079 c31079.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31079 : StrictCut c31079 := physical c31079 f31079 t31079 check31079
theorem check31166 : FifthStrict.CornerKernel.rawCheck f31166 t31166 c31166.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31166 : StrictCut c31166 := physical c31166 f31166 t31166 check31166
theorem check31195 : FifthStrict.CornerKernel.rawCheck f31195 t31195 c31195.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31195 : StrictCut c31195 := physical c31195 f31195 t31195 check31195
theorem check31214 : FifthStrict.CornerKernel.rawCheck f31214 t31214 c31214.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31214 : StrictCut c31214 := physical c31214 f31214 t31214 check31214
theorem check31345 : FifthStrict.CornerKernel.rawCheck f31345 t31345 c31345.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31345 : StrictCut c31345 := physical c31345 f31345 t31345 check31345
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31002
  · exact area31023
  · exact area31061
  · exact area31079
  · exact area31166
  · exact area31195
  · exact area31214
  · exact area31345
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0597
