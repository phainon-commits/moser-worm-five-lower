import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0757
def c31256 : Cut := ⟨31256,[(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,10611356628042660),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31256 : AnnotatedLeaf := [⟨⟨34248319730927719,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5616220112265464,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3596419738590896,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11744990790839104,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16851643665304751,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31256 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,1) .done (.branch (2,3) .done .done)) .done) .done)
def c31275 : Cut := ⟨31275,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31275 : AnnotatedLeaf := [⟨⟨25604295217708714,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11682253414244418,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22137921061669798,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10911516309157892,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1721608035147112,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31275 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)
def c31310 : Cut := ⟨31310,[(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,10611356628042660),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31310 : AnnotatedLeaf := [⟨⟨6778354828788406,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13111680155358719,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5897587218757845,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21251745457149096,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25018226377873867,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31310 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done)
def c31369 : Cut := ⟨31369,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,10611356628042660),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31369 : AnnotatedLeaf := [⟨⟨17035743396139471,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨5607201527910865,[0, 9, 7, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨26506977271468466,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6193109463138225,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16714562379270907,[0, 9, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t31369 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done)
def c31624 : Cut := ⟨31624,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31624 : AnnotatedLeaf := [⟨⟨1941372311862934,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26149864158872137,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨23418476164983393,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨16716619047119938,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3831262355089531,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31624 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)
def c31683 : Cut := ⟨31683,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f31683 : AnnotatedLeaf := [⟨⟨7588866724566419,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29396401001191278,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5787902235765124,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14504227185830289,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14780196890574823,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31683 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done))
def c31723 : Cut := ⟨31723,[(0,9432317002704587),(431528502873734856,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f31723 : AnnotatedLeaf := [⟨⟨33249190172815269,[4, 0, 6, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6952107233234468,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3676611265901419,[8, 0, 6, 10, 1, 11]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3515409492896914,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24664275873079863,[2, 6, 10, 1, 7, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t31723 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c31969 : Cut := ⟨31969,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31969 : AnnotatedLeaf := [⟨⟨21177869345610433,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20121151934803623,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17560643913489807,[0, 9, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7356107645810524,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5841821198213546,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31969 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def cuts : List Cut := [c31256,c31275,c31310,c31369,c31624,c31683,c31723,c31969]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31256,t31256,c31256.box),(f31275,t31275,c31275.box),(f31310,t31310,c31310.box),(f31369,t31369,c31369.box),(f31624,t31624,c31624.box),(f31683,t31683,c31683.box),(f31723,t31723,c31723.box),(f31969,t31969,c31969.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31256 : FifthStrict.CornerKernel.rawCheck f31256 t31256 c31256.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31256 : StrictCut c31256 := physical c31256 f31256 t31256 check31256
theorem check31275 : FifthStrict.CornerKernel.rawCheck f31275 t31275 c31275.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31275 : StrictCut c31275 := physical c31275 f31275 t31275 check31275
theorem check31310 : FifthStrict.CornerKernel.rawCheck f31310 t31310 c31310.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31310 : StrictCut c31310 := physical c31310 f31310 t31310 check31310
theorem check31369 : FifthStrict.CornerKernel.rawCheck f31369 t31369 c31369.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31369 : StrictCut c31369 := physical c31369 f31369 t31369 check31369
theorem check31624 : FifthStrict.CornerKernel.rawCheck f31624 t31624 c31624.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31624 : StrictCut c31624 := physical c31624 f31624 t31624 check31624
theorem check31683 : FifthStrict.CornerKernel.rawCheck f31683 t31683 c31683.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31683 : StrictCut c31683 := physical c31683 f31683 t31683 check31683
theorem check31723 : FifthStrict.CornerKernel.rawCheck f31723 t31723 c31723.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31723 : StrictCut c31723 := physical c31723 f31723 t31723 check31723
theorem check31969 : FifthStrict.CornerKernel.rawCheck f31969 t31969 c31969.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31969 : StrictCut c31969 := physical c31969 f31969 t31969 check31969
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31256
  · exact area31275
  · exact area31310
  · exact area31369
  · exact area31624
  · exact area31683
  · exact area31723
  · exact area31969
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0757
