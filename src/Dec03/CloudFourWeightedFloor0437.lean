import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0437
def c6777 : Cut := ⟨6777,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6777 : AnnotatedLeaf := [⟨⟨28685340380823494,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28033315856071445,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨7911356587984220,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,.terminal⟩,⟨⟨7427581213048774,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6777 : CornerProof.Search := .done
def c6796 : Cut := ⟨6796,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6796 : AnnotatedLeaf := [⟨⟨18203865594323807,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2137160432968952,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2710074654609017,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49006493356026158,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6796 : CornerProof.Search := .done
def c6807 : Cut := ⟨6807,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6807 : AnnotatedLeaf := [⟨⟨2636141259919235,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20102049630841406,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5273044096550619,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44046359050616673,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6807 : CornerProof.Search := .done
def c6808 : Cut := ⟨6808,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6808 : AnnotatedLeaf := [⟨⟨2636141259919235,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨20102049630841406,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5273044096550619,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44046359050616673,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t6808 : CornerProof.Search := .done
def c6825 : Cut := ⟨6825,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f6825 : AnnotatedLeaf := [⟨⟨165065501031753,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23318212250959453,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22129493327456816,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26444822958479912,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6825 : CornerProof.Search := .done
def c6835 : Cut := ⟨6835,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6835 : AnnotatedLeaf := [⟨⟨22099088431609224,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10192059567329210,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨23670037296220332,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨16096408742769168,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t6835 : CornerProof.Search := .done
def c6839 : Cut := ⟨6839,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6839 : AnnotatedLeaf := [⟨⟨22099088431609224,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨10192059567329210,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨23670037296220332,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨16096408742769168,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t6839 : CornerProof.Search := .done
def c6858 : Cut := ⟨6858,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6858 : AnnotatedLeaf := [⟨⟨28213933071600245,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18614178270751763,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12352382061562908,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12877100634013017,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6858 : CornerProof.Search := .done
def c6861 : Cut := ⟨6861,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6861 : AnnotatedLeaf := [⟨⟨45805300369418853,[4, 7, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3407625599619793,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨15254871736891052,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7589796331998235,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩]
def t6861 : CornerProof.Search := .done
def c6862 : Cut := ⟨6862,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f6862 : AnnotatedLeaf := [⟨⟨45805300369418853,[4, 7, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3407625599619793,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15254871736891052,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7589796331998235,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6862 : CornerProof.Search := .done
def c6864 : Cut := ⟨6864,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f6864 : AnnotatedLeaf := [⟨⟨9799356488461608,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨16845657840968020,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨36992757643327108,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8419822065171198,[0, 8, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t6864 : CornerProof.Search := .done
def c6875 : Cut := ⟨6875,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6875 : AnnotatedLeaf := [⟨⟨45805300369418853,[4, 7, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3407625599619793,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15254871736891052,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7589796331998235,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6875 : CornerProof.Search := .done
def c6876 : Cut := ⟨6876,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f6876 : AnnotatedLeaf := [⟨⟨45805300369418853,[4, 7, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3407625599619793,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15254871736891052,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7589796331998235,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6876 : CornerProof.Search := .done
def c6878 : Cut := ⟨6878,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f6878 : AnnotatedLeaf := [⟨⟨9799356488461608,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨16845657840968020,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨36992757643327108,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8419822065171198,[0, 8, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t6878 : CornerProof.Search := .done
def c6879 : Cut := ⟨6879,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6879 : AnnotatedLeaf := [⟨⟨45805300369418853,[4, 7, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3407625599619793,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨15254871736891052,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7589796331998235,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩]
def t6879 : CornerProof.Search := .done
def c6880 : Cut := ⟨6880,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6880 : AnnotatedLeaf := [⟨⟨45805300369418853,[4, 7, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3407625599619793,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15254871736891052,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7589796331998235,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6880 : CornerProof.Search := .done
def c6882 : Cut := ⟨6882,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6882 : AnnotatedLeaf := [⟨⟨9799356488461608,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨16845657840968020,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨36992757643327108,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8419822065171198,[0, 8, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t6882 : CornerProof.Search := .done
def c6883 : Cut := ⟨6883,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6883 : AnnotatedLeaf := [⟨⟨7037672167389993,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨21815149085182471,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14384425152227,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43190388360203243,[4, 7, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6883 : CornerProof.Search := .done
def cuts : List Cut := [c6777,c6796,c6807,c6808,c6825,c6835,c6839,c6858,c6861,c6862,c6864,c6875,c6876,c6878,c6879,c6880,c6882,c6883]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6777,t6777,c6777.box),(f6796,t6796,c6796.box),(f6807,t6807,c6807.box),(f6808,t6808,c6808.box),(f6825,t6825,c6825.box),(f6835,t6835,c6835.box),(f6839,t6839,c6839.box),(f6858,t6858,c6858.box),(f6861,t6861,c6861.box),(f6862,t6862,c6862.box),(f6864,t6864,c6864.box),(f6875,t6875,c6875.box),(f6876,t6876,c6876.box),(f6878,t6878,c6878.box),(f6879,t6879,c6879.box),(f6880,t6880,c6880.box),(f6882,t6882,c6882.box),(f6883,t6883,c6883.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6777 : FifthStrict.CornerKernel.rawCheck f6777 t6777 c6777.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6777 : StrictCut c6777 := physical c6777 f6777 t6777 check6777
theorem check6796 : FifthStrict.CornerKernel.rawCheck f6796 t6796 c6796.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6796 : StrictCut c6796 := physical c6796 f6796 t6796 check6796
theorem check6807 : FifthStrict.CornerKernel.rawCheck f6807 t6807 c6807.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6807 : StrictCut c6807 := physical c6807 f6807 t6807 check6807
theorem check6808 : FifthStrict.CornerKernel.rawCheck f6808 t6808 c6808.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6808 : StrictCut c6808 := physical c6808 f6808 t6808 check6808
theorem check6825 : FifthStrict.CornerKernel.rawCheck f6825 t6825 c6825.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6825 : StrictCut c6825 := physical c6825 f6825 t6825 check6825
theorem check6835 : FifthStrict.CornerKernel.rawCheck f6835 t6835 c6835.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6835 : StrictCut c6835 := physical c6835 f6835 t6835 check6835
theorem check6839 : FifthStrict.CornerKernel.rawCheck f6839 t6839 c6839.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6839 : StrictCut c6839 := physical c6839 f6839 t6839 check6839
theorem check6858 : FifthStrict.CornerKernel.rawCheck f6858 t6858 c6858.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6858 : StrictCut c6858 := physical c6858 f6858 t6858 check6858
theorem check6861 : FifthStrict.CornerKernel.rawCheck f6861 t6861 c6861.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6861 : StrictCut c6861 := physical c6861 f6861 t6861 check6861
theorem check6862 : FifthStrict.CornerKernel.rawCheck f6862 t6862 c6862.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6862 : StrictCut c6862 := physical c6862 f6862 t6862 check6862
theorem check6864 : FifthStrict.CornerKernel.rawCheck f6864 t6864 c6864.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6864 : StrictCut c6864 := physical c6864 f6864 t6864 check6864
theorem check6875 : FifthStrict.CornerKernel.rawCheck f6875 t6875 c6875.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6875 : StrictCut c6875 := physical c6875 f6875 t6875 check6875
theorem check6876 : FifthStrict.CornerKernel.rawCheck f6876 t6876 c6876.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6876 : StrictCut c6876 := physical c6876 f6876 t6876 check6876
theorem check6878 : FifthStrict.CornerKernel.rawCheck f6878 t6878 c6878.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6878 : StrictCut c6878 := physical c6878 f6878 t6878 check6878
theorem check6879 : FifthStrict.CornerKernel.rawCheck f6879 t6879 c6879.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6879 : StrictCut c6879 := physical c6879 f6879 t6879 check6879
theorem check6880 : FifthStrict.CornerKernel.rawCheck f6880 t6880 c6880.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6880 : StrictCut c6880 := physical c6880 f6880 t6880 check6880
theorem check6882 : FifthStrict.CornerKernel.rawCheck f6882 t6882 c6882.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6882 : StrictCut c6882 := physical c6882 f6882 t6882 check6882
theorem check6883 : FifthStrict.CornerKernel.rawCheck f6883 t6883 c6883.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6883 : StrictCut c6883 := physical c6883 f6883 t6883 check6883
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6777
  · exact area6796
  · exact area6807
  · exact area6808
  · exact area6825
  · exact area6835
  · exact area6839
  · exact area6858
  · exact area6861
  · exact area6862
  · exact area6864
  · exact area6875
  · exact area6876
  · exact area6878
  · exact area6879
  · exact area6880
  · exact area6882
  · exact area6883
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0437
