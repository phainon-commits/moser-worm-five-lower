import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0274
def c12858 : Cut := ⟨12858,[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-7938157293193922,-7803612254326228),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12858 : AnnotatedLeaf := [⟨⟨24610821099864331,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3589555388067655,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43857217549995948,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12858 : CornerProof.Search := .done
def c12893 : Cut := ⟨12893,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f12893 : AnnotatedLeaf := [⟨⟨12275999846608818,[6, 2, 7, 10, 1, 11, 3, 12, 4, 0]⟩,.terminal⟩,⟨⟨2072530031321296,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨57709064159997821,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t12893 : CornerProof.Search := .done
def c12910 : Cut := ⟨12910,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12910 : AnnotatedLeaf := [⟨⟨4456006446743566,[9, 6, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10819431448959195,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨56782156142225173,[9, 6, 2, 7, 1, 8, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t12910 : CornerProof.Search := .done
def c12958 : Cut := ⟨12958,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f12958 : AnnotatedLeaf := [⟨⟨19143281384544996,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861947158610288,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48052365494772651,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12958 : CornerProof.Search := .done
def c12960 : Cut := ⟨12960,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f12960 : AnnotatedLeaf := [⟨⟨19143281384544996,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861947158610288,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨48052365494772651,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12960 : CornerProof.Search := .done
def c12963 : Cut := ⟨12963,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f12963 : AnnotatedLeaf := [⟨⟨19143281384544996,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861947158610288,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨48052365494772651,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12963 : CornerProof.Search := .done
def c12965 : Cut := ⟨12965,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f12965 : AnnotatedLeaf := [⟨⟨17114514596213912,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨46647258840164497,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8295820601549525,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t12965 : CornerProof.Search := .done
def c12966 : Cut := ⟨12966,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]⟩
def f12966 : AnnotatedLeaf := [⟨⟨17114514596213912,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨46647258840164497,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8295820601549525,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t12966 : CornerProof.Search := .done
def c12967 : Cut := ⟨12967,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f12967 : AnnotatedLeaf := [⟨⟨19143281384544996,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861947158610288,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨48052365494772651,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12967 : CornerProof.Search := .done
def c12969 : Cut := ⟨12969,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]⟩
def f12969 : AnnotatedLeaf := [⟨⟨33626786194546823,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15847326840960025,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22583481002421086,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12969 : CornerProof.Search := .done
def c12975 : Cut := ⟨12975,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f12975 : AnnotatedLeaf := [⟨⟨10788085541680999,[2, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29590382969306335,[12, 0, 9, 6, 2, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨31679125526940600,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t12975 : CornerProof.Search := .done
def c12982 : Cut := ⟨12982,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f12982 : AnnotatedLeaf := [⟨⟨22297559473114056,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨29233697446473027,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨20526337118340851,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩]
def t12982 : CornerProof.Search := .done
def c12983 : Cut := ⟨12983,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12983 : AnnotatedLeaf := [⟨⟨22297559473114056,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨29233697446473027,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20526337118340851,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t12983 : CornerProof.Search := .done
def c12990 : Cut := ⟨12990,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12990 : AnnotatedLeaf := [⟨⟨4810799458193867,[9, 6, 2, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30768816856139097,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36477977723594970,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12990 : CornerProof.Search := .done
def c12991 : Cut := ⟨12991,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12991 : AnnotatedLeaf := [⟨⟨38573107069598810,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28794110814620588,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4690376153708536,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t12991 : CornerProof.Search := .done
def c12997 : Cut := ⟨12997,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12997 : AnnotatedLeaf := [⟨⟨4810799458193867,[9, 6, 2, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30768816856139097,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36477977723594970,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12997 : CornerProof.Search := .done
def c13016 : Cut := ⟨13016,[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-8341792409797002,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13016 : AnnotatedLeaf := [⟨⟨1835933314975062,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6857447254759622,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨63364213468193250,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t13016 : CornerProof.Search := .done
def c13017 : Cut := ⟨13017,[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-8341792409797002,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13017 : AnnotatedLeaf := [⟨⟨1835933314975062,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6857447254759622,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨63364213468193250,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t13017 : CornerProof.Search := .done
def cuts : List Cut := [c12858,c12893,c12910,c12958,c12960,c12963,c12965,c12966,c12967,c12969,c12975,c12982,c12983,c12990,c12991,c12997,c13016,c13017]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12858,t12858,c12858.box),(f12893,t12893,c12893.box),(f12910,t12910,c12910.box),(f12958,t12958,c12958.box),(f12960,t12960,c12960.box),(f12963,t12963,c12963.box),(f12965,t12965,c12965.box),(f12966,t12966,c12966.box),(f12967,t12967,c12967.box),(f12969,t12969,c12969.box),(f12975,t12975,c12975.box),(f12982,t12982,c12982.box),(f12983,t12983,c12983.box),(f12990,t12990,c12990.box),(f12991,t12991,c12991.box),(f12997,t12997,c12997.box),(f13016,t13016,c13016.box),(f13017,t13017,c13017.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12858 : FifthStrict.CornerKernel.rawCheck f12858 t12858 c12858.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12858 : StrictCut c12858 := physical c12858 f12858 t12858 check12858
theorem check12893 : FifthStrict.CornerKernel.rawCheck f12893 t12893 c12893.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12893 : StrictCut c12893 := physical c12893 f12893 t12893 check12893
theorem check12910 : FifthStrict.CornerKernel.rawCheck f12910 t12910 c12910.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12910 : StrictCut c12910 := physical c12910 f12910 t12910 check12910
theorem check12958 : FifthStrict.CornerKernel.rawCheck f12958 t12958 c12958.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12958 : StrictCut c12958 := physical c12958 f12958 t12958 check12958
theorem check12960 : FifthStrict.CornerKernel.rawCheck f12960 t12960 c12960.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12960 : StrictCut c12960 := physical c12960 f12960 t12960 check12960
theorem check12963 : FifthStrict.CornerKernel.rawCheck f12963 t12963 c12963.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12963 : StrictCut c12963 := physical c12963 f12963 t12963 check12963
theorem check12965 : FifthStrict.CornerKernel.rawCheck f12965 t12965 c12965.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12965 : StrictCut c12965 := physical c12965 f12965 t12965 check12965
theorem check12966 : FifthStrict.CornerKernel.rawCheck f12966 t12966 c12966.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12966 : StrictCut c12966 := physical c12966 f12966 t12966 check12966
theorem check12967 : FifthStrict.CornerKernel.rawCheck f12967 t12967 c12967.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12967 : StrictCut c12967 := physical c12967 f12967 t12967 check12967
theorem check12969 : FifthStrict.CornerKernel.rawCheck f12969 t12969 c12969.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12969 : StrictCut c12969 := physical c12969 f12969 t12969 check12969
theorem check12975 : FifthStrict.CornerKernel.rawCheck f12975 t12975 c12975.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12975 : StrictCut c12975 := physical c12975 f12975 t12975 check12975
theorem check12982 : FifthStrict.CornerKernel.rawCheck f12982 t12982 c12982.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12982 : StrictCut c12982 := physical c12982 f12982 t12982 check12982
theorem check12983 : FifthStrict.CornerKernel.rawCheck f12983 t12983 c12983.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12983 : StrictCut c12983 := physical c12983 f12983 t12983 check12983
theorem check12990 : FifthStrict.CornerKernel.rawCheck f12990 t12990 c12990.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12990 : StrictCut c12990 := physical c12990 f12990 t12990 check12990
theorem check12991 : FifthStrict.CornerKernel.rawCheck f12991 t12991 c12991.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12991 : StrictCut c12991 := physical c12991 f12991 t12991 check12991
theorem check12997 : FifthStrict.CornerKernel.rawCheck f12997 t12997 c12997.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12997 : StrictCut c12997 := physical c12997 f12997 t12997 check12997
theorem check13016 : FifthStrict.CornerKernel.rawCheck f13016 t13016 c13016.box = true := check_of_batch batchCheckOK 16 rfl
theorem area13016 : StrictCut c13016 := physical c13016 f13016 t13016 check13016
theorem check13017 : FifthStrict.CornerKernel.rawCheck f13017 t13017 c13017.box = true := check_of_batch batchCheckOK 17 rfl
theorem area13017 : StrictCut c13017 := physical c13017 f13017 t13017 check13017
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12858
  · exact area12893
  · exact area12910
  · exact area12958
  · exact area12960
  · exact area12963
  · exact area12965
  · exact area12966
  · exact area12967
  · exact area12969
  · exact area12975
  · exact area12982
  · exact area12983
  · exact area12990
  · exact area12991
  · exact area12997
  · exact area13016
  · exact area13017
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0274
