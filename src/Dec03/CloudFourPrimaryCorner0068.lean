import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0068
def c26050 : Cut := ⟨26050,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26050 : AnnotatedLeaf := [⟨⟨4626804806700288,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨32339225802011648,[6, 2, 7, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨18870957403042560,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨16220606026173440,[0, 6, 2, 10, 11, 12]⟩,.terminal⟩]
def t26050 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c27126 : Cut := ⟨27126,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-6393563673746170,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27126 : AnnotatedLeaf := [⟨⟨46716272157536000,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨12239172373192960,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨8787807368492288,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨4314342138706688,[6, 2, 1, 8, 5, 4]⟩,.terminal⟩]
def t27126 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done .done))
def c32781 : Cut := ⟨32781,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-6799241983428197,-2719696793371279),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f32781 : AnnotatedLeaf := [⟨⟨28481858378747648,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨24542332459163904,[4, 12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨13926267057916672,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨5107136142099712,[9, 2, 7, 1, 11, 8, 5, 12]⟩,.terminal⟩]
def t32781 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c35419 : Cut := ⟨35419,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def f35419 : AnnotatedLeaf := [⟨⟨26640971866387968,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨23836825577001728,[0, 2, 1, 11, 7]⟩,.terminal⟩,⟨⟨8400128024635904,[0, 9, 2, 11, 7]⟩,.terminal⟩,⟨⟨13179668569902336,[0, 9, 2, 1, 7]⟩,.terminal⟩]
def t35419 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c267 : Cut := ⟨267,[(66026219018932111,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-14785916375263794,-12916323731298583),(-16318180760227671,-13598483966856393),(-16722071501145601,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f267 : AnnotatedLeaf := [⟨⟨41362554536978688,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11532994689623040,[5, 1, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8491577242848000,[5, 10, 1, 11, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6912882953588480,[9, 5, 10, 1, 11, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3757584614889728,[7, 0, 8, 9, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t267 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
def c383 : Cut := ⟨383,[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17848010206499012,18017991256084717),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-9384634770583838,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-405236056198618)]⟩
def f383 : AnnotatedLeaf := [⟨⟨31096353948458240,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6887346255077632,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨1814987905497856,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨12372843882044928,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨19886062046849280,[7, 0, 8, 5, 1, 3]⟩,.terminal⟩]
def t383 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c2288 : Cut := ⟨2288,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,3537118876014220),(0,5439393586742556),(-13700832771988014,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f2288 : AnnotatedLeaf := [⟨⟨33463524971036928,[9, 2, 10, 3, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13697931061152768,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17566300010909952,[4, 0, 9, 2, 10, 11, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5779162605696768,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1550675389131520,[10, 1, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t2288 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c3506 : Cut := ⟨3506,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3506 : AnnotatedLeaf := [⟨⟨10935019866553856,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨15189379166260992,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨13941288231208448,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨25848654420955648,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6143252352948992,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩]
def t3506 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c26050,c27126,c32781,c35419,c267,c383,c2288,c3506]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26050,t26050,c26050.box),(f27126,t27126,c27126.box),(f32781,t32781,c32781.box),(f35419,t35419,c35419.box),(f267,t267,c267.box),(f383,t383,c383.box),(f2288,t2288,c2288.box),(f3506,t3506,c3506.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26050 : FifthStrict.CornerKernel.rawCheck f26050 t26050 c26050.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26050 : StrictCut c26050 := physical c26050 f26050 t26050 check26050
theorem check27126 : FifthStrict.CornerKernel.rawCheck f27126 t27126 c27126.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27126 : StrictCut c27126 := physical c27126 f27126 t27126 check27126
theorem check32781 : FifthStrict.CornerKernel.rawCheck f32781 t32781 c32781.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32781 : StrictCut c32781 := physical c32781 f32781 t32781 check32781
theorem check35419 : FifthStrict.CornerKernel.rawCheck f35419 t35419 c35419.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35419 : StrictCut c35419 := physical c35419 f35419 t35419 check35419
theorem check267 : FifthStrict.CornerKernel.rawCheck f267 t267 c267.box = true := check_of_batch batchCheckOK 4 rfl
theorem area267 : StrictCut c267 := physical c267 f267 t267 check267
theorem check383 : FifthStrict.CornerKernel.rawCheck f383 t383 c383.box = true := check_of_batch batchCheckOK 5 rfl
theorem area383 : StrictCut c383 := physical c383 f383 t383 check383
theorem check2288 : FifthStrict.CornerKernel.rawCheck f2288 t2288 c2288.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2288 : StrictCut c2288 := physical c2288 f2288 t2288 check2288
theorem check3506 : FifthStrict.CornerKernel.rawCheck f3506 t3506 c3506.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3506 : StrictCut c3506 := physical c3506 f3506 t3506 check3506
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26050
  · exact area27126
  · exact area32781
  · exact area35419
  · exact area267
  · exact area383
  · exact area2288
  · exact area3506
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0068
