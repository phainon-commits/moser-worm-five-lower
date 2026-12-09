import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0243
def c8932 : Cut := ⟨8932,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-116427057566782)]⟩
def f8932 : AnnotatedLeaf := [⟨⟨23812853309688537,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7424126563241940,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40820614164997457,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t8932 : CornerProof.Search := .done
def c8934 : Cut := ⟨8934,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-151084598571204)]⟩
def f8934 : AnnotatedLeaf := [⟨⟨23812853309688537,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7424126563241940,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40820614164997457,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t8934 : CornerProof.Search := .done
def c8946 : Cut := ⟨8946,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8946 : AnnotatedLeaf := [⟨⟨1606790167770385,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3684186032244280,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨66766617837913269,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8946 : CornerProof.Search := .done
def c8947 : Cut := ⟨8947,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2333846751984653)]⟩
def f8947 : AnnotatedLeaf := [⟨⟨23812853309688537,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7424126563241940,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40820614164997457,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t8947 : CornerProof.Search := .done
def c8948 : Cut := ⟨8948,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8948 : AnnotatedLeaf := [⟨⟨42382294941042792,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7647985649430029,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨22027313447455113,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t8948 : CornerProof.Search := .done
def c8949 : Cut := ⟨8949,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8949 : AnnotatedLeaf := [⟨⟨42382294941042792,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7647985649430029,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22027313447455113,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t8949 : CornerProof.Search := .done
def c8962 : Cut := ⟨8962,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-38317346205608)]⟩
def f8962 : AnnotatedLeaf := [⟨⟨20349307462460350,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨8980355495118854,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨42727931080348730,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,.terminal⟩]
def t8962 : CornerProof.Search := .done
def c8965 : Cut := ⟨8965,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f8965 : AnnotatedLeaf := [⟨⟨17829819883877287,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1190963734918418,[12, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨53036810419132229,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8965 : CornerProof.Search := .done
def c8968 : Cut := ⟨8968,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f8968 : AnnotatedLeaf := [⟨⟨12059724238308342,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨11498775684561433,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48499094115058159,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8968 : CornerProof.Search := .done
def c8979 : Cut := ⟨8979,[(70447617613949886,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8979 : AnnotatedLeaf := [⟨⟨22459041406044181,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨23842662071377294,[0, 9, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨25755890560506459,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t8979 : CornerProof.Search := .done
def c9003 : Cut := ⟨9003,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f9003 : AnnotatedLeaf := [⟨⟨26454902905581918,[0, 9, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨5347166928018224,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨40255524204327792,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 8 .terminal)⟩]
def t9003 : CornerProof.Search := .done
def c9010 : Cut := ⟨9010,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9010 : AnnotatedLeaf := [⟨⟨43059185431635011,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨11526211769132774,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17472196837160149,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9010 : CornerProof.Search := .done
def c9039 : Cut := ⟨9039,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9039 : AnnotatedLeaf := [⟨⟨8517196230183224,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23597374058104515,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨39943023749640196,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t9039 : CornerProof.Search := .done
def c9051 : Cut := ⟨9051,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f9051 : AnnotatedLeaf := [⟨⟨6991758653736095,[12, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨737596160263820,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨64328239223928020,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t9051 : CornerProof.Search := .done
def c9060 : Cut := ⟨9060,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f9060 : AnnotatedLeaf := [⟨⟨2093422338079059,[12, 0, 9, 6, 2, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨7086779489784435,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨62877392210064441,[9, 6, 2, 7, 1, 8, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩]
def t9060 : CornerProof.Search := .done
def c9061 : Cut := ⟨9061,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9061 : AnnotatedLeaf := [⟨⟨22847918970092228,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32672268716927836,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16537406350907870,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9061 : CornerProof.Search := .done
def c9069 : Cut := ⟨9069,[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,16063156685136457),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]⟩
def f9069 : AnnotatedLeaf := [⟨⟨18157774260685596,[8, 0, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24108628404462171,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨29791191372780167,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t9069 : CornerProof.Search := .done
def c9076 : Cut := ⟨9076,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9076 : AnnotatedLeaf := [⟨⟨31827536140254651,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨40093461559247315,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨136596338425968,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9076 : CornerProof.Search := .done
def cuts : List Cut := [c8932,c8934,c8946,c8947,c8948,c8949,c8962,c8965,c8968,c8979,c9003,c9010,c9039,c9051,c9060,c9061,c9069,c9076]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8932,t8932,c8932.box),(f8934,t8934,c8934.box),(f8946,t8946,c8946.box),(f8947,t8947,c8947.box),(f8948,t8948,c8948.box),(f8949,t8949,c8949.box),(f8962,t8962,c8962.box),(f8965,t8965,c8965.box),(f8968,t8968,c8968.box),(f8979,t8979,c8979.box),(f9003,t9003,c9003.box),(f9010,t9010,c9010.box),(f9039,t9039,c9039.box),(f9051,t9051,c9051.box),(f9060,t9060,c9060.box),(f9061,t9061,c9061.box),(f9069,t9069,c9069.box),(f9076,t9076,c9076.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8932 : FifthStrict.CornerKernel.rawCheck f8932 t8932 c8932.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8932 : StrictCut c8932 := physical c8932 f8932 t8932 check8932
theorem check8934 : FifthStrict.CornerKernel.rawCheck f8934 t8934 c8934.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8934 : StrictCut c8934 := physical c8934 f8934 t8934 check8934
theorem check8946 : FifthStrict.CornerKernel.rawCheck f8946 t8946 c8946.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8946 : StrictCut c8946 := physical c8946 f8946 t8946 check8946
theorem check8947 : FifthStrict.CornerKernel.rawCheck f8947 t8947 c8947.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8947 : StrictCut c8947 := physical c8947 f8947 t8947 check8947
theorem check8948 : FifthStrict.CornerKernel.rawCheck f8948 t8948 c8948.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8948 : StrictCut c8948 := physical c8948 f8948 t8948 check8948
theorem check8949 : FifthStrict.CornerKernel.rawCheck f8949 t8949 c8949.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8949 : StrictCut c8949 := physical c8949 f8949 t8949 check8949
theorem check8962 : FifthStrict.CornerKernel.rawCheck f8962 t8962 c8962.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8962 : StrictCut c8962 := physical c8962 f8962 t8962 check8962
theorem check8965 : FifthStrict.CornerKernel.rawCheck f8965 t8965 c8965.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8965 : StrictCut c8965 := physical c8965 f8965 t8965 check8965
theorem check8968 : FifthStrict.CornerKernel.rawCheck f8968 t8968 c8968.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8968 : StrictCut c8968 := physical c8968 f8968 t8968 check8968
theorem check8979 : FifthStrict.CornerKernel.rawCheck f8979 t8979 c8979.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8979 : StrictCut c8979 := physical c8979 f8979 t8979 check8979
theorem check9003 : FifthStrict.CornerKernel.rawCheck f9003 t9003 c9003.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9003 : StrictCut c9003 := physical c9003 f9003 t9003 check9003
theorem check9010 : FifthStrict.CornerKernel.rawCheck f9010 t9010 c9010.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9010 : StrictCut c9010 := physical c9010 f9010 t9010 check9010
theorem check9039 : FifthStrict.CornerKernel.rawCheck f9039 t9039 c9039.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9039 : StrictCut c9039 := physical c9039 f9039 t9039 check9039
theorem check9051 : FifthStrict.CornerKernel.rawCheck f9051 t9051 c9051.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9051 : StrictCut c9051 := physical c9051 f9051 t9051 check9051
theorem check9060 : FifthStrict.CornerKernel.rawCheck f9060 t9060 c9060.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9060 : StrictCut c9060 := physical c9060 f9060 t9060 check9060
theorem check9061 : FifthStrict.CornerKernel.rawCheck f9061 t9061 c9061.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9061 : StrictCut c9061 := physical c9061 f9061 t9061 check9061
theorem check9069 : FifthStrict.CornerKernel.rawCheck f9069 t9069 c9069.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9069 : StrictCut c9069 := physical c9069 f9069 t9069 check9069
theorem check9076 : FifthStrict.CornerKernel.rawCheck f9076 t9076 c9076.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9076 : StrictCut c9076 := physical c9076 f9076 t9076 check9076
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8932
  · exact area8934
  · exact area8946
  · exact area8947
  · exact area8948
  · exact area8949
  · exact area8962
  · exact area8965
  · exact area8968
  · exact area8979
  · exact area9003
  · exact area9010
  · exact area9039
  · exact area9051
  · exact area9060
  · exact area9061
  · exact area9069
  · exact area9076
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0243
