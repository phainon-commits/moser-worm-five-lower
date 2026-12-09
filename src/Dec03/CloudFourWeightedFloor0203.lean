import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0203
def c3863 : Cut := ⟨3863,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3863 : AnnotatedLeaf := [⟨⟨8552269399390057,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨47036052866613135,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16469271771924743,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3863 : CornerProof.Search := .done
def c3865 : Cut := ⟨3865,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3865 : AnnotatedLeaf := [⟨⟨35265919235659158,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20022659363874535,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16769015438394241,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3865 : CornerProof.Search := .done
def c3872 : Cut := ⟨3872,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-862100657949471)]⟩
def f3872 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3872 : CornerProof.Search := .done
def c3873 : Cut := ⟨3873,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3873 : AnnotatedLeaf := [⟨⟨2109536287493848,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17225927580931232,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨52722130169502855,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3873 : CornerProof.Search := .done
def c3874 : Cut := ⟨3874,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-936637033222304)]⟩
def f3874 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3874 : CornerProof.Search := .done
def c3876 : Cut := ⟨3876,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-123898709492574)]⟩
def f3876 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3876 : CornerProof.Search := .done
def c3878 : Cut := ⟨3878,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-244473402172180)]⟩
def f3878 : AnnotatedLeaf := [⟨⟨22335681182951852,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43442925439493831,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6278987415482251,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3878 : CornerProof.Search := .done
def c3879 : Cut := ⟨3879,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8652988622032511),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3879 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3879 : CornerProof.Search := .done
def c3881 : Cut := ⟨3881,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-648012502031205)]⟩
def f3881 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3881 : CornerProof.Search := .done
def c3883 : Cut := ⟨3883,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-683382692640662)]⟩
def f3883 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3883 : CornerProof.Search := .done
def c3884 : Cut := ⟨3884,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2950424849192753)]⟩
def f3884 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3884 : CornerProof.Search := .done
def c3885 : Cut := ⟨3885,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2452064440763278)]⟩
def f3885 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3885 : CornerProof.Search := .done
def c3886 : Cut := ⟨3886,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2302616270152675)]⟩
def f3886 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3886 : CornerProof.Search := .done
def c3888 : Cut := ⟨3888,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2881560847722586)]⟩
def f3888 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3888 : CornerProof.Search := .done
def c3889 : Cut := ⟨3889,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2855638848843382)]⟩
def f3889 : AnnotatedLeaf := [⟨⟨6883888939864475,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨17724649303363140,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47449055794700319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3889 : CornerProof.Search := .done
def c3919 : Cut := ⟨3919,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3919 : AnnotatedLeaf := [⟨⟨24042613319978854,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39551517403294376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8463463314654705,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3919 : CornerProof.Search := .done
def c3921 : Cut := ⟨3921,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3921 : AnnotatedLeaf := [⟨⟨24042613319978854,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39551517403294376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8463463314654705,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3921 : CornerProof.Search := .done
def c3930 : Cut := ⟨3930,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3930 : AnnotatedLeaf := [⟨⟨17995878554892731,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3874571419064523,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50187144063970680,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3930 : CornerProof.Search := .done
def cuts : List Cut := [c3863,c3865,c3872,c3873,c3874,c3876,c3878,c3879,c3881,c3883,c3884,c3885,c3886,c3888,c3889,c3919,c3921,c3930]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3863,t3863,c3863.box),(f3865,t3865,c3865.box),(f3872,t3872,c3872.box),(f3873,t3873,c3873.box),(f3874,t3874,c3874.box),(f3876,t3876,c3876.box),(f3878,t3878,c3878.box),(f3879,t3879,c3879.box),(f3881,t3881,c3881.box),(f3883,t3883,c3883.box),(f3884,t3884,c3884.box),(f3885,t3885,c3885.box),(f3886,t3886,c3886.box),(f3888,t3888,c3888.box),(f3889,t3889,c3889.box),(f3919,t3919,c3919.box),(f3921,t3921,c3921.box),(f3930,t3930,c3930.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3863 : FifthStrict.CornerKernel.rawCheck f3863 t3863 c3863.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3863 : StrictCut c3863 := physical c3863 f3863 t3863 check3863
theorem check3865 : FifthStrict.CornerKernel.rawCheck f3865 t3865 c3865.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3865 : StrictCut c3865 := physical c3865 f3865 t3865 check3865
theorem check3872 : FifthStrict.CornerKernel.rawCheck f3872 t3872 c3872.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3872 : StrictCut c3872 := physical c3872 f3872 t3872 check3872
theorem check3873 : FifthStrict.CornerKernel.rawCheck f3873 t3873 c3873.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3873 : StrictCut c3873 := physical c3873 f3873 t3873 check3873
theorem check3874 : FifthStrict.CornerKernel.rawCheck f3874 t3874 c3874.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3874 : StrictCut c3874 := physical c3874 f3874 t3874 check3874
theorem check3876 : FifthStrict.CornerKernel.rawCheck f3876 t3876 c3876.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3876 : StrictCut c3876 := physical c3876 f3876 t3876 check3876
theorem check3878 : FifthStrict.CornerKernel.rawCheck f3878 t3878 c3878.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3878 : StrictCut c3878 := physical c3878 f3878 t3878 check3878
theorem check3879 : FifthStrict.CornerKernel.rawCheck f3879 t3879 c3879.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3879 : StrictCut c3879 := physical c3879 f3879 t3879 check3879
theorem check3881 : FifthStrict.CornerKernel.rawCheck f3881 t3881 c3881.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3881 : StrictCut c3881 := physical c3881 f3881 t3881 check3881
theorem check3883 : FifthStrict.CornerKernel.rawCheck f3883 t3883 c3883.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3883 : StrictCut c3883 := physical c3883 f3883 t3883 check3883
theorem check3884 : FifthStrict.CornerKernel.rawCheck f3884 t3884 c3884.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3884 : StrictCut c3884 := physical c3884 f3884 t3884 check3884
theorem check3885 : FifthStrict.CornerKernel.rawCheck f3885 t3885 c3885.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3885 : StrictCut c3885 := physical c3885 f3885 t3885 check3885
theorem check3886 : FifthStrict.CornerKernel.rawCheck f3886 t3886 c3886.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3886 : StrictCut c3886 := physical c3886 f3886 t3886 check3886
theorem check3888 : FifthStrict.CornerKernel.rawCheck f3888 t3888 c3888.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3888 : StrictCut c3888 := physical c3888 f3888 t3888 check3888
theorem check3889 : FifthStrict.CornerKernel.rawCheck f3889 t3889 c3889.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3889 : StrictCut c3889 := physical c3889 f3889 t3889 check3889
theorem check3919 : FifthStrict.CornerKernel.rawCheck f3919 t3919 c3919.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3919 : StrictCut c3919 := physical c3919 f3919 t3919 check3919
theorem check3921 : FifthStrict.CornerKernel.rawCheck f3921 t3921 c3921.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3921 : StrictCut c3921 := physical c3921 f3921 t3921 check3921
theorem check3930 : FifthStrict.CornerKernel.rawCheck f3930 t3930 c3930.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3930 : StrictCut c3930 := physical c3930 f3930 t3930 check3930
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3863
  · exact area3865
  · exact area3872
  · exact area3873
  · exact area3874
  · exact area3876
  · exact area3878
  · exact area3879
  · exact area3881
  · exact area3883
  · exact area3884
  · exact area3885
  · exact area3886
  · exact area3888
  · exact area3889
  · exact area3919
  · exact area3921
  · exact area3930
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0203
