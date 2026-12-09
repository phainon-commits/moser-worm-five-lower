import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0216
def c34727 : Cut := ⟨34727,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,4249526239642621),(-2152720621883098,-1076360310941549)]⟩
def f34727 : AnnotatedLeaf := [⟨⟨20205493484296448,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨31388916012236288,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,.terminal⟩,⟨⟨522816193725184,[0, 6, 7, 3, 4]⟩,.terminal⟩,⟨⟨19940368347670016,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩]
def t34727 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c35384 : Cut := ⟨35384,[(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f35384 : AnnotatedLeaf := [⟨⟨23672914083435008,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨11053640378495232,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨19026762298703360,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨18304277277294336,[6, 7, 0, 8, 3, 1]⟩,.terminal⟩]
def t35384 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,2) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)) .done))
def c388 : Cut := ⟨388,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f388 : AnnotatedLeaf := [⟨⟨23804461672408832,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18247015983314176,[7, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨13377793879380224,[1, 7, 12, 0, 9, 8, 2, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10577807706491904,[3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6050514796332800,[1, 7, 12, 0, 9, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t388 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))))
def c707 : Cut := ⟨707,[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]⟩
def f707 : AnnotatedLeaf := [⟨⟨16433373795568384,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33995414176320256,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨8375544207130368,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7087946516536576,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6165315342372352,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩]
def t707 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)) .done)
def c740 : Cut := ⟨740,[(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-7389995539653028,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f740 : AnnotatedLeaf := [⟨⟨20924645711502592,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18362945111352064,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17271224513225984,[7, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9047221403727616,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6451557298119680,[12, 0, 9, 7, 2, 1, 3, 6]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩]
def t740 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))))
def c892 : Cut := ⟨892,[(60131020892241743,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1869791545442755),(-538180155470775,0)]⟩
def f892 : AnnotatedLeaf := [⟨⟨29860686199322368,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14421924925143808,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14141836215636224,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11639642412663552,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1993504285161984,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t892 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done) .done)
def c905 : Cut := ⟨905,[(60720540704910780,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f905 : AnnotatedLeaf := [⟨⟨24705960368324352,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17642333322387456,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17062389556672000,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6972010923081472,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5674899867462656,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t905 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done) .done))
def c1151 : Cut := ⟨1151,[(65141939299928555,65436699206263074),(337352712799856244,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f1151 : AnnotatedLeaf := [⟨⟨38553758407853824,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3347388593101568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15568786701327104,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3269280802758400,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11318379532887040,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t1151 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) (.branch (0,1) .done .done) .done) .done) .done)))
def cuts : List Cut := [c34727,c35384,c388,c707,c740,c892,c905,c1151]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34727,t34727,c34727.box),(f35384,t35384,c35384.box),(f388,t388,c388.box),(f707,t707,c707.box),(f740,t740,c740.box),(f892,t892,c892.box),(f905,t905,c905.box),(f1151,t1151,c1151.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34727 : FifthStrict.CornerKernel.rawCheck f34727 t34727 c34727.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34727 : StrictCut c34727 := physical c34727 f34727 t34727 check34727
theorem check35384 : FifthStrict.CornerKernel.rawCheck f35384 t35384 c35384.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35384 : StrictCut c35384 := physical c35384 f35384 t35384 check35384
theorem check388 : FifthStrict.CornerKernel.rawCheck f388 t388 c388.box = true := check_of_batch batchCheckOK 2 rfl
theorem area388 : StrictCut c388 := physical c388 f388 t388 check388
theorem check707 : FifthStrict.CornerKernel.rawCheck f707 t707 c707.box = true := check_of_batch batchCheckOK 3 rfl
theorem area707 : StrictCut c707 := physical c707 f707 t707 check707
theorem check740 : FifthStrict.CornerKernel.rawCheck f740 t740 c740.box = true := check_of_batch batchCheckOK 4 rfl
theorem area740 : StrictCut c740 := physical c740 f740 t740 check740
theorem check892 : FifthStrict.CornerKernel.rawCheck f892 t892 c892.box = true := check_of_batch batchCheckOK 5 rfl
theorem area892 : StrictCut c892 := physical c892 f892 t892 check892
theorem check905 : FifthStrict.CornerKernel.rawCheck f905 t905 c905.box = true := check_of_batch batchCheckOK 6 rfl
theorem area905 : StrictCut c905 := physical c905 f905 t905 check905
theorem check1151 : FifthStrict.CornerKernel.rawCheck f1151 t1151 c1151.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1151 : StrictCut c1151 := physical c1151 f1151 t1151 check1151
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34727
  · exact area35384
  · exact area388
  · exact area707
  · exact area740
  · exact area892
  · exact area905
  · exact area1151
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0216
