import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0687
def c30773 : Cut := ⟨30773,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30773 : AnnotatedLeaf := [⟨⟨30261850824919488,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16230496412289203,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2425755855317816,[0, 9, 8, 3, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19381417845106116,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3758073100295310,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t30773 : CornerProof.Search := .done
def c30782 : Cut := ⟨30782,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f30782 : AnnotatedLeaf := [⟨⟨6730288889473289,[8, 5, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3992213299601404,[8, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6639353286570399,[2, 3, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨40699240137305815,[2, 1, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨13996498424977027,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t30782 : CornerProof.Search := .done
def c30786 : Cut := ⟨30786,[(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30786 : AnnotatedLeaf := [⟨⟨18985658803279607,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20409902947482162,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1273290618243952,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24013364085708312,[8, 3, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7375377583213900,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30786 : CornerProof.Search := .done
def c30788 : Cut := ⟨30788,[(14148475504056880,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-679924198342820,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def f30788 : AnnotatedLeaf := [⟨⟨14600739599570988,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21554576935638307,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20313053629575206,[0, 9, 8, 10, 1, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5147670218719856,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10441553654423576,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30788 : CornerProof.Search := .done
def c30790 : Cut := ⟨30790,[(16506554754733027,18864634005409174),(130873398412526144,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]⟩
def f30790 : AnnotatedLeaf := [⟨⟨20269036023278039,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8379762726629723,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19978263455208669,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7526890268575906,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15903641564235596,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30790 : CornerProof.Search := .done
def c30802 : Cut := ⟨30802,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-339962099171410,0),(2152720621883097,4305441243766194)]⟩
def f30802 : AnnotatedLeaf := [⟨⟨18785966294512579,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20902639816747826,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10593600582163157,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19632444794017034,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨2142942550487338,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30802 : CornerProof.Search := .done
def c30807 : Cut := ⟨30807,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30807 : AnnotatedLeaf := [⟨⟨18785966294512579,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20902639816747826,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10593600582163157,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19632444794017034,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2142942550487338,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t30807 : CornerProof.Search := .done
def c30821 : Cut := ⟨30821,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,0),(-2152720621883098,-1076360310941549)]⟩
def f30821 : AnnotatedLeaf := [⟨⟨14978390423504819,[9, 8, 5, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨3746249310046742,[9, 10, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨25102904859507538,[4, 0, 9, 2, 3, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22551230522762020,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5678818922106815,[9, 8, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩]
def t30821 : CornerProof.Search := .done
def c30828 : Cut := ⟨30828,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2039772595028460,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f30828 : AnnotatedLeaf := [⟨⟨13391348864359626,[4, 12, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9960936707950001,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23928225780553721,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10632593396255277,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14144489288809308,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30828 : CornerProof.Search := .done
def c30829 : Cut := ⟨30829,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2039772595028460,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f30829 : AnnotatedLeaf := [⟨⟨13391348864359626,[4, 12, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9960936707950001,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23928225780553721,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10632593396255277,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14144489288809308,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30829 : CornerProof.Search := .done
def c30830 : Cut := ⟨30830,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]⟩
def f30830 : AnnotatedLeaf := [⟨⟨13391348864359626,[4, 12, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9960936707950001,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23928225780553721,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10632593396255277,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨14144489288809308,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t30830 : CornerProof.Search := .done
def c30832 : Cut := ⟨30832,[(9432317002704587,11790396253380733),(130873398412526144,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f30832 : AnnotatedLeaf := [⟨⟨4778088975849056,[12, 0, 9, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨19104781713521689,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15509064972413944,[0, 9, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨15752924443641061,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16912733932502184,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30832 : CornerProof.Search := .done
def c30840 : Cut := ⟨30840,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f30840 : AnnotatedLeaf := [⟨⟨13391348864359626,[4, 12, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9960936707950001,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23928225780553721,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10632593396255277,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14144489288809308,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t30840 : CornerProof.Search := .done
def c30841 : Cut := ⟨30841,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f30841 : AnnotatedLeaf := [⟨⟨13506620334290822,[4, 0, 9, 8, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨13124498913107690,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10497028778460744,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21946625731552044,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨12982820280516633,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩]
def t30841 : CornerProof.Search := .done
def c30843 : Cut := ⟨30843,[(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30843 : AnnotatedLeaf := [⟨⟨8986064978582449,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10409301756196110,[0, 9, 2, 10, 3, 1, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30018905157594250,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15912989019449384,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6730333126105740,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30843 : CornerProof.Search := .done
def c30859 : Cut := ⟨30859,[(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30859 : AnnotatedLeaf := [⟨⟨3634556580523440,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11437798963219470,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6742421652196731,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15285499889294468,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34957316952693826,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t30859 : CornerProof.Search := .done
def c30875 : Cut := ⟨30875,[(2358079250676146,4716158501352293),(120262041784483484,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f30875 : AnnotatedLeaf := [⟨⟨8973987117015376,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25770011398979696,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18949447393331692,[0, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1996065755119978,[0, 9, 2, 5, 3, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨16368082373481191,[0, 2, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t30875 : CornerProof.Search := .done
def c30886 : Cut := ⟨30886,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]⟩
def f30886 : AnnotatedLeaf := [⟨⟨27233253543996898,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13988545846672126,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨11104177130682664,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3418165896245285,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16313451620330960,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t30886 : CornerProof.Search := .done
def cuts : List Cut := [c30773,c30782,c30786,c30788,c30790,c30802,c30807,c30821,c30828,c30829,c30830,c30832,c30840,c30841,c30843,c30859,c30875,c30886]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30773,t30773,c30773.box),(f30782,t30782,c30782.box),(f30786,t30786,c30786.box),(f30788,t30788,c30788.box),(f30790,t30790,c30790.box),(f30802,t30802,c30802.box),(f30807,t30807,c30807.box),(f30821,t30821,c30821.box),(f30828,t30828,c30828.box),(f30829,t30829,c30829.box),(f30830,t30830,c30830.box),(f30832,t30832,c30832.box),(f30840,t30840,c30840.box),(f30841,t30841,c30841.box),(f30843,t30843,c30843.box),(f30859,t30859,c30859.box),(f30875,t30875,c30875.box),(f30886,t30886,c30886.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30773 : FifthStrict.CornerKernel.rawCheck f30773 t30773 c30773.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30773 : StrictCut c30773 := physical c30773 f30773 t30773 check30773
theorem check30782 : FifthStrict.CornerKernel.rawCheck f30782 t30782 c30782.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30782 : StrictCut c30782 := physical c30782 f30782 t30782 check30782
theorem check30786 : FifthStrict.CornerKernel.rawCheck f30786 t30786 c30786.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30786 : StrictCut c30786 := physical c30786 f30786 t30786 check30786
theorem check30788 : FifthStrict.CornerKernel.rawCheck f30788 t30788 c30788.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30788 : StrictCut c30788 := physical c30788 f30788 t30788 check30788
theorem check30790 : FifthStrict.CornerKernel.rawCheck f30790 t30790 c30790.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30790 : StrictCut c30790 := physical c30790 f30790 t30790 check30790
theorem check30802 : FifthStrict.CornerKernel.rawCheck f30802 t30802 c30802.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30802 : StrictCut c30802 := physical c30802 f30802 t30802 check30802
theorem check30807 : FifthStrict.CornerKernel.rawCheck f30807 t30807 c30807.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30807 : StrictCut c30807 := physical c30807 f30807 t30807 check30807
theorem check30821 : FifthStrict.CornerKernel.rawCheck f30821 t30821 c30821.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30821 : StrictCut c30821 := physical c30821 f30821 t30821 check30821
theorem check30828 : FifthStrict.CornerKernel.rawCheck f30828 t30828 c30828.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30828 : StrictCut c30828 := physical c30828 f30828 t30828 check30828
theorem check30829 : FifthStrict.CornerKernel.rawCheck f30829 t30829 c30829.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30829 : StrictCut c30829 := physical c30829 f30829 t30829 check30829
theorem check30830 : FifthStrict.CornerKernel.rawCheck f30830 t30830 c30830.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30830 : StrictCut c30830 := physical c30830 f30830 t30830 check30830
theorem check30832 : FifthStrict.CornerKernel.rawCheck f30832 t30832 c30832.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30832 : StrictCut c30832 := physical c30832 f30832 t30832 check30832
theorem check30840 : FifthStrict.CornerKernel.rawCheck f30840 t30840 c30840.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30840 : StrictCut c30840 := physical c30840 f30840 t30840 check30840
theorem check30841 : FifthStrict.CornerKernel.rawCheck f30841 t30841 c30841.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30841 : StrictCut c30841 := physical c30841 f30841 t30841 check30841
theorem check30843 : FifthStrict.CornerKernel.rawCheck f30843 t30843 c30843.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30843 : StrictCut c30843 := physical c30843 f30843 t30843 check30843
theorem check30859 : FifthStrict.CornerKernel.rawCheck f30859 t30859 c30859.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30859 : StrictCut c30859 := physical c30859 f30859 t30859 check30859
theorem check30875 : FifthStrict.CornerKernel.rawCheck f30875 t30875 c30875.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30875 : StrictCut c30875 := physical c30875 f30875 t30875 check30875
theorem check30886 : FifthStrict.CornerKernel.rawCheck f30886 t30886 c30886.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30886 : StrictCut c30886 := physical c30886 f30886 t30886 check30886
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30773
  · exact area30782
  · exact area30786
  · exact area30788
  · exact area30790
  · exact area30802
  · exact area30807
  · exact area30821
  · exact area30828
  · exact area30829
  · exact area30830
  · exact area30832
  · exact area30840
  · exact area30841
  · exact area30843
  · exact area30859
  · exact area30875
  · exact area30886
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0687
