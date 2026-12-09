import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0617
def c19235 : Cut := ⟨19235,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f19235 : AnnotatedLeaf := [⟨⟨6835904058612362,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21595158187333399,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2996082342215035,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12127663380559032,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3494102999088621,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25008683070119484,[2, 7, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t19235 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def c19241 : Cut := ⟨19241,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19241 : AnnotatedLeaf := [⟨⟨8714133750685875,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨50695768118560310,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1704039386618388,[9, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨2113084623819679,[2, 1, 4, 12, 9]⟩,.terminal⟩,⟨⟨4256851515326578,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4573716642917105,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19241 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c19256 : Cut := ⟨19256,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19256 : AnnotatedLeaf := [⟨⟨13488108017806538,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2563379300263445,[2, 7, 10, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6891493538051267,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30426496992714750,[2, 7, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17007646194669044,[0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1680469994422889,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t19256 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done (.branch (1,0) .done .done)))
def c19294 : Cut := ⟨19294,[(61310060517579817,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f19294 : AnnotatedLeaf := [⟨⟨1895241110322206,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19198393967628164,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15775240320204321,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25527445768139818,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1205646909649880,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨8455625961983544,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t19294 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c19327 : Cut := ⟨19327,[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19327 : AnnotatedLeaf := [⟨⟨1422202390851246,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20177595584962255,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2613452698821154,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20035062277248314,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16554059564928570,[4, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11255221521116395,[5, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t19327 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)
def c19404 : Cut := ⟨19404,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f19404 : AnnotatedLeaf := [⟨⟨5194334217409994,[2, 7, 10, 1, 11, 5, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20894878370073691,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1212272463724399,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26219931692497858,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7344199775451986,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11191977518770006,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19404 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def c19449 : Cut := ⟨19449,[(58951981266903670,60131020892241743),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(12918559768513571,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,9518938776799473),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19449 : AnnotatedLeaf := [⟨⟨17715071335906025,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨7610858046159581,[0, 9, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8546905071801903,[7, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨15561626102857282,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18740914877913750,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3882218603289392,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t19449 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))
def c19546 : Cut := ⟨19546,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f19546 : AnnotatedLeaf := [⟨⟨855351816604825,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1897485636111620,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨79524994645197,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22462528295482205,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨43430316340716233,[2, 7, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3332386954367854,[0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19546 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c19235,c19241,c19256,c19294,c19327,c19404,c19449,c19546]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19235,t19235,c19235.box),(f19241,t19241,c19241.box),(f19256,t19256,c19256.box),(f19294,t19294,c19294.box),(f19327,t19327,c19327.box),(f19404,t19404,c19404.box),(f19449,t19449,c19449.box),(f19546,t19546,c19546.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19235 : FifthStrict.CornerKernel.rawCheck f19235 t19235 c19235.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19235 : StrictCut c19235 := physical c19235 f19235 t19235 check19235
theorem check19241 : FifthStrict.CornerKernel.rawCheck f19241 t19241 c19241.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19241 : StrictCut c19241 := physical c19241 f19241 t19241 check19241
theorem check19256 : FifthStrict.CornerKernel.rawCheck f19256 t19256 c19256.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19256 : StrictCut c19256 := physical c19256 f19256 t19256 check19256
theorem check19294 : FifthStrict.CornerKernel.rawCheck f19294 t19294 c19294.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19294 : StrictCut c19294 := physical c19294 f19294 t19294 check19294
theorem check19327 : FifthStrict.CornerKernel.rawCheck f19327 t19327 c19327.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19327 : StrictCut c19327 := physical c19327 f19327 t19327 check19327
theorem check19404 : FifthStrict.CornerKernel.rawCheck f19404 t19404 c19404.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19404 : StrictCut c19404 := physical c19404 f19404 t19404 check19404
theorem check19449 : FifthStrict.CornerKernel.rawCheck f19449 t19449 c19449.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19449 : StrictCut c19449 := physical c19449 f19449 t19449 check19449
theorem check19546 : FifthStrict.CornerKernel.rawCheck f19546 t19546 c19546.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19546 : StrictCut c19546 := physical c19546 f19546 t19546 check19546
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19235
  · exact area19241
  · exact area19256
  · exact area19294
  · exact area19327
  · exact area19404
  · exact area19449
  · exact area19546
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0617
